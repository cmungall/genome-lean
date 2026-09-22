// Independent finite-domain and differential checks against compiled Bend.
// No implementation code is generated here; expected results use JS/BigInt.
import assert from 'node:assert/strict';
import compiled from './API.bend';

// Bend's JS bridge names imported constructors relative to the entry module.
// Use one compiled entry point and translate only that transport representation.
const owners: Record<string,string> = {};
function own(module: string, names: string) {
  for (const name of names.split(' ')) owners[name] = `../${module}.${name}`;
}
own('Genome/Coord', 'Space Span Plus Minus Before Meets Overlaps Starts During Finishes Equal FinishedBy Contains StartedBy OverlappedBy MetBy After Upstream Downstream Adjacent Intersects Includes Within Prefix Suffix Coextensive Disjoint');
own('Genome/Seq', 'A C G T Sequence Codon Ala Arg Asn Asp Cys Gln Glu Gly His Ile Leu Lys Met Phe Pro Ser Thr Trp Tyr Val');
own('Genome/Transcript', 'Exon Transcript CDS');
own('Genome/Variant', 'Edit SNV Insertion Deletion Unsupported Synonymous AminoAcidChange Frameshift InframeIndel Change');
own('Genome/Assembly', 'Block Chain');
own('Genome/Feature', 'Genomic Coding Variant Region Gene Intron SequenceVariant SynonymousVariant');
own('Biochemistry', 'Integer Atom Composition Species Term Reaction');
function bridge(value: any, encode: boolean): any {
  if (value === null || typeof value !== 'object') return value;
  const out: any = {};
  for (const [key, v] of Object.entries(value)) {
    if (key === '$') {
      const name = v as string;
      out.$ = encode ? (Object.keys(value).length > 1 ? name : name.startsWith('Feature.') ? '../Genome/' + name : owners[name] ?? name)
        : name.slice(name.lastIndexOf('.') + 1);
    } else out[key] = bridge(v, encode);
  }
  return out;
}
function moduleAPI(prefix: string): any {
  return new Proxy({}, {get(_, name: string) {
    const fn = compiled[prefix + name];
    assert.equal(typeof fn, 'function', 'Missing compiled export: ' + prefix + name);
    return (...args: any[]) => bridge(fn(...args.map(x => bridge(x, true))), false);
  }});
}
const C=moduleAPI('../Genome/Coord.'),S=moduleAPI('../Genome/Seq.'),T=moduleAPI('../Genome/Transcript.');
const V=moduleAPI('../Genome/Variant.'),A=moduleAPI('../Genome/Assembly.'),F=moduleAPI('../Genome/Feature.');
const B=moduleAPI('../Biochemistry.'),G=moduleAPI('../Genome.'),API=moduleAPI('');

let checks = 0;
function eq(actual: any, expected: any, label: string) {
  assert.deepStrictEqual(actual, expected, label);
  checks++;
}
const tag = ($: string, fields = {}) => ({ $, ...fields });
const some = (value: any) => tag('Some', { value });
const none = tag('None');
const list = (xs: any[]) => xs.reduceRight((tail, head) => tag('Con', { head, tail }), tag('Nil'));
function array(xs: any): any[] {
  const out = [];
  while (xs.$ === 'Con') { out.push(xs.head); xs = xs.tail; }
  assert.equal(xs.$, 'Nil');
  return out;
}
const space = (name: string, length: number | bigint) => tag('Space', { name, length: BigInt(length) });
const span = (s: any, lo: number, hi: number) => tag('Span', { space: s, lo: BigInt(lo), hi: BigInt(hi) });
const dna = (text: string) => list([...text].map(b => tag(b)));
const textDNA = (xs: any) => array(xs).map(b => b.$).join('');
const complement = (s: string) => [...s].map(b => ({ A: 'T', C: 'G', G: 'C', T: 'A' })[b]).join('');
const revcomp = (s: string) => complement([...s].reverse().join(''));
const sequence = (s: any, text: string) => tag('Sequence', { space: s, bases: dna(text) });
const cs = space('finite', 8);
const spans: any[] = [];
for (let lo = 0; lo <= 8; lo++) for (let hi = lo; hi <= 8; hi++) spans.push(span(cs, lo, hi));
const relations = ['Before', 'Meets', 'Overlaps', 'Starts', 'During', 'Finishes', 'Equal', 'FinishedBy', 'Contains', 'StartedBy', 'OverlappedBy', 'MetBy', 'After'];
function holds(a: bigint, b: bigint, c: bigint, d: bigint): boolean[] {
  return [b<c, b===c, a<c && c<b && b<d, a===c && b<d, c<a && b<d,
    c<a && b===d, a===c && b===d, a<c && b===d, a<c && d<b,
    a===c && d<b, c<a && a<d && d<b, d===a, d<a];
}
for (const x of spans) {
  eq(C.reverse(x), some({ ...x, lo: 8n-x.hi, hi: 8n-x.lo }), 'reverse coordinates');
  eq(C.reverse(C.reverse(x).value), some(x), 'reverse involution');
  for (let p = 0n; p <= 9n; p++) eq(C.mem(x,p), x.lo<=p && p<x.hi, 'base membership');
  for (const y of spans) {
    const {lo:a,hi:b}=x, {lo:c,hi:d}=y;
    const overlap = (a>c?a:c)<(b<d?b:d);
    eq(C.overlaps(x,y), overlap, 'span intersection including empties');
    eq(C.disjoint(x,y), !overlap, 'disjoint');
    eq(C.contains(x,y), a<=c && d<=b, 'endpoint containment');
    eq(C.abuts(x,y), b===c, 'directional abutment');
    eq(C.append(x,y), b===c?some({...x,hi:d}):none, 'append');
    if (a===b || c===d) {
      eq(C.classifyAllen(x,y),none,'empty Allen rejection');
      continue;
    }
    const truth=holds(a,b,c,d);
    eq(truth.filter(Boolean).length,1,'independent Allen exclusivity');
    const name=relations[truth.indexOf(true)];
    eq(C.classifyAllen(x,y),some(tag(name)),'Allen classification');
    for (let i=0;i<relations.length;i++) eq(C.holds(tag(relations[i]),x,y),truth[i],'Allen endpoint semantics');
    eq(C.classifyAllen(y,x),some(C.converse(tag(name))),'Allen converse');
    const gia = {Upstream:b<=c,Downstream:d<=a,Adjacent:b===c||d===a,Intersects:a<d&&c<b,
      Includes:a<=c&&d<=b,Within:c<=a&&b<=d,Prefix:a===c&&b<=d,Suffix:c<=a&&b===d,
      Coextensive:a===c&&b===d,Disjoint:b<=c||d<=a};
    for(const [name,want] of Object.entries(gia)) eq(C.gia(tag(name),x,y),want,'GIA '+name);
  }
}
eq(C.make(cs,9n,9n),none,'out of bounds');
eq(C.make(cs,3n,2n),none,'reversed interval');
eq(C.classifyAllen(span(cs,0,2),span(space('other',8),0,2)),none,'mismatched spaces');
eq(C.makeRegion(space('empty',0),0n,0n),none,'empty space has no region');

// The published NCBI row is intentionally independent of the implementation.
const order='TCAG';
const row='FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG';
const code: Record<string,string>={};
let tableIndex=0;
for(const a of order) for(const b of order) for(const c of order) code[a+b+c]=row[tableIndex++];
function translate(text: string): string | null {
  if(text.length%3) return null;
  let result='';
  for(let i=0;i<text.length;i+=3) result+=code[text.slice(i,i+3)];
  return result;
}
function protein(result: any): string | null { return result.$==='None'?null:S.showProtein(result.value); }
function classify(before: string,after: string): any {
  const bp=translate(before),ap=translate(after);
  if(bp===null) return none;
  return some(tag(ap===null?'Frameshift':bp===ap?'Synonymous':before.length===after.length?'AminoAcidChange':'InframeIndel'));
}
for(const [triplet,aa] of Object.entries(code)) eq(protein(API.translate(dna(triplet))),aa,'standard '+triplet);
const sequences=['','A','AC','ATG','ATGTAAGCT','GCTGCC','TTT','TTC','TGA','AAGG','ATGCAT'];
for(const seq of sequences) {
  eq(S.show(S.revcomp(dna(seq))),revcomp(seq),'reverse complement');
  eq(S.show(S.revcomp(S.revcomp(dna(seq)))),seq,'reverse complement involution');
  eq(protein(API.translate(dna(seq))),translate(seq),'complete translation');
  const partition=S.partition(dna(seq));
  if(seq.length%3) eq(partition,none,'reject incomplete partition');
  else eq(textDNA(S.flatten(partition.value)),seq,'partition flatten');
  for(const after of sequences) {
    eq(API.classify(dna(seq),dna(after)),classify(seq,after),'sequence effect');
    eq(API.synonymous(dna(seq),dna(after)),translate(seq)!==null&&translate(seq)===translate(after),'semantic synonymy');
  }
}
eq(protein(API.customTranslate(dna('TAATGAGGG'))),'MMM','custom genetic code');
eq(S.parse('ACNT'),none,'reject ambiguity');
eq(S.parse('acgt'),none,'strict DNA parser');

// Many exon layouts and both strands; expected coordinates are generated by
// explicitly enumerating genomic bases in transcription order.
for(const layout of [[[0,3],[7,10]],[[1,4],[8,11]],[[0,1],[3,5],[8,11]],[[0,6]],[[0,3],[3,6]]]) {
  for(const minus of [false,true]) {
    const g=space('g',12),t=space('t',layout.reduce((n,[lo,hi])=>n+hi-lo,0));
    const orientation=tag(minus?'Minus':'Plus');
    const ordered=minus?[...layout].reverse():layout;
    let offset=0;
    const exonObjects=ordered.map(([lo,hi])=>{
      const e=tag('Exon',{genomic:span(g,lo,hi),cdna:span(t,offset,offset+hi-lo),strand:orientation});
      offset+=hi-lo;return e;
    });
    const tx=tag('Transcript',{genome:g,cdna:t,strand:orientation,exons:list(exonObjects)});
    const positions=ordered.flatMap(([lo,hi])=>{
      const ps=Array.from({length:hi-lo},(_,i)=>lo+i);return minus?ps.reverse():ps;
    });
    const refText='ATGAAAAGCTTT';const ref=sequence(g,refText);
    const matureText=positions.map(p=>minus?complement(refText[p]):refText[p]).join('');
    const mature=sequence(t,matureText);
    const cds=tag('CDS',{span:span(t,0,Number(t.length))});
    eq(T.valid(tx),true,'valid generated transcript');
    eq(T.splice(tx,ref),some(mature),'splice oracle');
    for(let p=0;p<=12;p++) {
      const q=positions.indexOf(p);
      eq(T.toCDNA(tx,BigInt(p)),q<0?none:some(BigInt(q)),'point projection');
    }
    for(let q=0;q<=positions.length;q++) eq(T.toGenomic(tx,BigInt(q)),q===positions.length?none:some(BigInt(positions[q])),'inverse projection');
    eq(T.splice(tx,sequence(space('wrong',12),refText)),none,'reference space mismatch');
    const badTiling=exonObjects.map((e,i)=>i?e:{...e,cdna:{...e.cdna,lo:1n}});
    eq(T.valid({...tx,exons:list(badTiling)}),false,'reject cDNA gap');
    eq(T.valid({...tx,exons:list([...exonObjects,exonObjects[0]])}),false,'reject duplicate exon');
    eq(T.valid({...tx,strand:tag(minus?'Plus':'Minus')}),false,'reject mixed strand');
    if(exonObjects.length>1) eq(T.valid({...tx,exons:list([...exonObjects].reverse())}),false,'reject order');
    for(let lo=0;lo<=12;lo++) for(let hi=lo;hi<=12;hi++) {
      const refAllele=refText.slice(lo,hi);
      const alt=lo===hi?'A':hi-lo===1?({A:'C',C:'G',G:'T',T:'A'})[refAllele]:'';
      const e=tag('Edit',{span:span(g,lo,hi),ref:dna(refAllele),alt:dna(alt)});
      const genomicAfter=refText.slice(0,lo)+alt+refText.slice(hi);
      eq(V.apply(e,ref),some(dna(genomicAfter)),'genomic edit application');
      const hits=exonObjects.filter(ex=>Number(ex.genomic.lo)<=lo&&hi<=Number(ex.genomic.hi)&&
        (lo!==hi||(Number(ex.genomic.lo)<lo&&lo<Number(ex.genomic.hi))));
      let projected:any=null;
      if(hits.length===1) {
        const ex=hits[0];
        const pLo=Number(ex.cdna.lo)+(minus?Number(ex.genomic.hi)-hi:lo-Number(ex.genomic.lo));
        const pHi=pLo+hi-lo;
        projected=tag('Edit',{span:span(t,pLo,pHi),ref:dna(minus?revcomp(refAllele):refAllele),alt:dna(minus?revcomp(alt):alt)});
      }
      eq(V.projectTranscript(e,tx),projected?some(projected):none,'edit projection oracle');
      let wanted=none;
      if(projected && !(lo===hi&&(projected.span.lo===0n||projected.span.lo===t.length))) {
        const edited=matureText.slice(0,Number(projected.span.lo))+textDNA(projected.alt)+matureText.slice(Number(projected.span.hi));
        wanted=classify(matureText,edited);
      }
      eq(G.classifyCodingEffect(tx,cds,ref,e),wanted,'coding effect oracle');
      if(hi-lo===1&&projected) {
        const afterSplice=T.splice(tx,sequence(g,genomicAfter));
        const afterEdit=V.apply(projected,mature);
        eq(afterEdit,some(afterSplice.value.bases),'SNV commutes with splicing');
      }
    }
    const envelope=span(g,Math.min(...layout.map(e=>e[0])),Math.max(...layout.map(e=>e[1])));
    eq(F.realizes(tag('Genomic',{transcript:tx,extent:envelope}),tag('Gene')),true,'exact envelope');
    for(const e of exonObjects) eq(F.realizes(tag('Genomic',{transcript:tx,extent:e.genomic}),tag('Feature.Exon')),true,'SO exon');
  }
}
// CDS boundaries strictly inside an exon remain unclassified for insertions.
{
  const g=space('inner-g',6),t=space('inner-t',6);
  const tx=tag('Transcript',{genome:g,cdna:t,strand:tag('Plus'),exons:list([
    tag('Exon',{genomic:span(g,0,6),cdna:span(t,0,6),strand:tag('Plus')})])});
  const cds=tag('CDS',{span:span(t,1,4)}),ref=sequence(g,'AAAAAA');
  for(const p of [1,2,4]) {
    const e=tag('Edit',{span:span(g,p,p),ref:dna(''),alt:dna('G')});
    eq(G.classifyCodingEffect(tx,cds,ref,e),p===2?some(tag('Frameshift')):none,'interior CDS boundary');
  }
  eq(T.codonAt(cds,sequence(t,'ATGGCT'),0n),some(tag('Codon',{first:tag('T'),second:tag('G'),third:tag('G')})),'CDS codon lookup offset');
  eq(T.codonAt(cds,sequence(t,'ATGGCT'),1n),none,'codon lookup rejects upper boundary');
  eq(V.make(span(g,0,2),dna('A'),dna('')),none,'edit reference length mismatch');
}
// Empty transcript is valid only for an empty mature space.
const emptyTx=tag('Transcript',{genome:space('g',0),cdna:space('t',0),strand:tag('Plus'),exons:list([])});
eq(T.valid(emptyTx),true,'empty transcript');
eq(T.splice(emptyTx,sequence(space('g',0),'')),some(sequence(space('t',0),'')),'empty splice');
eq(T.valid({...emptyTx,cdna:space('t',1)}),false,'empty exons cannot cover bases');

// Every contained span roundtrips through both block orientations.
for(const minus of [false,true]) {
  const dst=space('destination',30);
  const b=tag('Block',{src:span(cs,2,7),dst:span(dst,10,15),strand:tag(minus?'Minus':'Plus')});
  for(const x of spans) {
    const hit=A.mapSpan(b,x);
    if(2n<=x.lo&&x.hi<=7n) {
      const want=span(dst,Number(minus?17n-x.hi:x.lo+8n),Number(minus?17n-x.lo:x.hi+8n));
      eq(hit,some(want),'block arithmetic');
      eq(A.mapSpan(A.inverse(b),hit.value),some(x),'block inverse');
    } else eq(hit,none,'block crossing rejection');
  }
}
const destination=space('d',30);
const baseBlock=tag('Block',{src:span(cs,1,7),dst:span(destination,10,16),strand:tag('Plus')});
const partialBlock=tag('Block',{src:span(cs,3,5),dst:span(destination,20,22),strand:tag('Plus')});
const chain=tag('Chain',{source:cs,target:destination,blocks:list([baseBlock,partialBlock])});
eq(array(A.candidates(chain.blocks,span(cs,1,7))).length,1,'one full candidate');
eq(array(A.sourceHits(chain.blocks,span(cs,1,7))).length,2,'two source hits');
eq(A.mapChain(chain,span(cs,1,7)),none,'partial duplicate rejected');
eq(A.mapChain({...chain,target:space('wrong',30)},span(cs,1,7)),none,'mixed chain target rejected');

// Exact stoichiometry, independently summed using signed BigInt arithmetic.
const integer=(n:bigint)=>tag('Integer',{positive:n>0n?n:0n,negative:n<0n?-n:0n});
const intValue=(x:any)=>x.positive-x.negative;
const atom=(element:string,count:bigint)=>tag('Atom',{element,count});
const term=(species:string,coefficient:bigint)=>tag('Term',{species,coefficient});
const reaction=(a:any[],b:any[])=>tag('Reaction',{reactants:list(a),products:list(b)});
let seed=12345;
function rnd(n:number) { seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n; }
for(let sample=0;sample<100;sample++) {
  const elements=['C','H','N','O','custom-isotope'];
  const records=Array.from({length:5},(_,i)=>({name:'s'+i,counts:elements.map(()=>BigInt(rnd(7))),charge:BigInt(rnd(9)-4)}));
  const catalog=list(records.map(r=>tag('Species',{name:r.name,composition:tag('Composition',{atoms:list(elements.map((e,i)=>atom(e,r.counts[i]))),charge:integer(r.charge)})})));
  const left=records.map(r=>term(r.name,BigInt(rnd(6))));
  const right=sample%3===0?[...left]:records.map(r=>term(r.name,BigInt(rnd(6))));
  const r=reaction(left,right);
  const count=(side:any[],name:string)=>side.filter(t=>t.species===name).reduce((n,t)=>n+t.coefficient,0n);
  const atomTotals=(side:any[],i:number)=>records.reduce((n,s)=>n+count(side,s.name)*s.counts[i],0n);
  const chargeTotals=(side:any[])=>records.reduce((n,s)=>n+count(side,s.name)*s.charge,0n);
  const balanced=elements.every((_,i)=>atomTotals(left,i)===atomTotals(right,i))&&chargeTotals(left)===chargeTotals(right);
  eq(B.checkBalance(catalog,r),balanced,'independent conservation');
  eq(B.checkBalance(catalog,B.reverse(r)),balanced,'reverse conservation');
  eq(B.reverse(B.reverse(r)),r,'reaction involution');
  eq(intValue(B.chargeTotal(catalog,r.reactants)),chargeTotals(left),'signed charge total');
  eq(intValue(B.chargeResidual(catalog,r).value),chargeTotals(right)-chargeTotals(left),'charge residual');
  for(let i=0;i<elements.length;i++) {
    eq(B.atomTotal(catalog,r.reactants,elements[i]),atomTotals(left,i),'atom totals');
    eq(intValue(B.atomResidual(catalog,r,elements[i]).value),atomTotals(right,i)-atomTotals(left,i),'atom residual');
  }
  for(const s of records) eq(intValue(B.net(r,s.name)),count(right,s.name)-count(left,s.name),'signed net');
  for(const n of [0n,1n,3n,100n]) eq(B.checkBalance(catalog,B.scale(r,n)),n===0n||balanced,'scaling conservation');
  eq(B.checkBalance(catalog,reaction([...left,term('missing',0n)],right)),false,'unknown species even at zero coefficient');
  eq(B.checkBalance(list([...array(catalog),array(catalog)[0]]),r),false,'duplicate species identity');
}
const bigCatalog=list([tag('Species',{name:'big',composition:tag('Composition',{atoms:list([atom('X',1_000_000n)]),charge:integer(-1_000_000n)})})]);
const big=reaction([term('big',10_000_000n)],[term('big',10_000_000n)]);
eq(B.atomTotal(bigCatalog,big.reactants,'X'),10_000_000_000_000n,'beyond 32-bit arithmetic');
eq(intValue(B.chargeTotal(bigCatalog,big.reactants)),-10_000_000_000_000n,'beyond signed 32-bit charge');
eq(B.checkBalance(bigCatalog,big),true,'large exact balance');
eq(B.checkBalance(bigCatalog,reaction([term('big',1n),term('big',2n)],[term('big',3n)])),true,'repeated additive terms');
const duplicateAtoms=list([tag('Species',{name:'x',composition:tag('Composition',{atoms:list([atom('H',1n),atom('H',2n)]),charge:integer(0n)})})]);
eq(B.checkBalance(duplicateAtoms,reaction([term('x',1n)],[term('x',1n)])),false,'duplicate element keys');
console.log(`${checks.toLocaleString('en-US')} compiled-backend assertions passed.`);
