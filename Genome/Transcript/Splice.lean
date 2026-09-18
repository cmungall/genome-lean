import Genome.Strand
import Genome.Seq.ReverseComplement

namespace Genome

/-- An oriented, length-preserving match between a genomic exon and cDNA. -/
structure ExonProjection (G Tx : Space) where
  genomic : Region G
  cdna : Region Tx
  strand : Strand
  same_len : genomic.span.len = cdna.span.len
  deriving DecidableEq, Repr

namespace ExonProjection

/-- The arithmetic part of genomic-to-cDNA projection. -/
def cdnaCoord (e : ExonProjection G Tx) (p : Nat) : Nat :=
  match e.strand with
  | .plus => e.cdna.span.lo + (p - e.genomic.span.lo)
  | .minus => e.cdna.span.lo + (e.genomic.span.hi - 1 - p)

/-- The arithmetic part of cDNA-to-genomic projection. -/
def genomicCoord (e : ExonProjection G Tx) (p : Nat) : Nat :=
  match e.strand with
  | .plus => e.genomic.span.lo + (p - e.cdna.span.lo)
  | .minus => e.genomic.span.hi - 1 - (p - e.cdna.span.lo)

def toCDNA (e : ExonProjection G Tx) (p : Nat) : Option Nat :=
  if e.genomic.span.Mem p then some (e.cdnaCoord p) else none

def toGenomic (e : ExonProjection G Tx) (p : Nat) : Option Nat :=
  if e.cdna.span.Mem p then some (e.genomicCoord p) else none

theorem cdnaCoord_mem (e : ExonProjection G Tx) (hp : e.genomic.span.Mem p) :
    e.cdna.span.Mem (e.cdnaCoord p) := by
  have h := e.same_len
  have hn := e.cdna.nonempty
  unfold Span.len at h
  unfold Span.Mem at hp ⊢
  cases hs : e.strand <;> simp only [cdnaCoord, hs] <;> omega

theorem genomicCoord_mem (e : ExonProjection G Tx) (hp : e.cdna.span.Mem p) :
    e.genomic.span.Mem (e.genomicCoord p) := by
  have h := e.same_len
  have hn := e.genomic.nonempty
  unfold Span.len at h
  unfold Span.Mem at hp ⊢
  cases hs : e.strand <;> simp only [genomicCoord, hs] <;> omega

theorem genomicCoord_cdnaCoord (e : ExonProjection G Tx)
    (hp : e.genomic.span.Mem p) : e.genomicCoord (e.cdnaCoord p) = p := by
  unfold Span.Mem at hp
  cases hs : e.strand <;> simp only [cdnaCoord, genomicCoord, hs] <;> omega

theorem cdnaCoord_genomicCoord (e : ExonProjection G Tx)
    (hp : e.cdna.span.Mem p) : e.cdnaCoord (e.genomicCoord p) = p := by
  have h := e.same_len
  have hn := e.genomic.nonempty
  unfold Span.len at h
  unfold Span.Mem at hp
  cases hs : e.strand <;> simp only [cdnaCoord, genomicCoord, hs] <;> omega

@[simp] theorem toCDNA_none_iff (e : ExonProjection G Tx) :
    e.toCDNA p = none ↔ ¬ e.genomic.span.Mem p := by
  simp [toCDNA]

@[simp] theorem toGenomic_none_iff (e : ExonProjection G Tx) :
    e.toGenomic p = none ↔ ¬ e.cdna.span.Mem p := by
  simp [toGenomic]

theorem toCDNA_mem (e : ExonProjection G Tx) (h : e.toCDNA p = some q) :
    e.cdna.span.Mem q := by
  unfold toCDNA at h
  split_ifs at h with hp
  · cases h
    exact e.cdnaCoord_mem hp

theorem toGenomic_mem (e : ExonProjection G Tx) (h : e.toGenomic p = some q) :
    e.genomic.span.Mem q := by
  unfold toGenomic at h
  split_ifs at h with hp
  · cases h
    exact e.genomicCoord_mem hp

theorem toCDNA_bounded (e : ExonProjection G Tx) (h : e.toCDNA p = some q) :
    q < Tx.length := lt_of_lt_of_le (e.toCDNA_mem h).2 e.cdna.span.bounded

theorem toGenomic_bounded (e : ExonProjection G Tx) (h : e.toGenomic p = some q) :
    q < G.length := lt_of_lt_of_le (e.toGenomic_mem h).2 e.genomic.span.bounded

/-- Every successful projection has an exact inverse, on either strand. -/
theorem roundtrip_genomic (e : ExonProjection G Tx) (hp : e.genomic.span.Mem p) :
    (e.toCDNA p).bind e.toGenomic = some p := by
  simp [toCDNA, hp, toGenomic, e.cdnaCoord_mem hp, e.genomicCoord_cdnaCoord hp]

theorem roundtrip_cdna (e : ExonProjection G Tx) (hp : e.cdna.span.Mem p) :
    (e.toGenomic p).bind e.toCDNA = some p := by
  simp [toGenomic, hp, toCDNA, e.genomicCoord_mem hp, e.cdnaCoord_genomicCoord hp]

/-- The open genomic gap between consecutive exons, when the gap is nonempty. -/
def intronBetween (a b : ExonProjection G Tx) : Option (Region G) :=
  match a.strand with
  | .plus =>
      if h : a.genomic.span.hi < b.genomic.span.lo then
        some ⟨⟨a.genomic.span.hi, b.genomic.span.lo, Nat.le_of_lt h,
          le_trans b.genomic.span.ordered b.genomic.span.bounded⟩, h⟩
      else none
  | .minus =>
      if h : b.genomic.span.hi < a.genomic.span.lo then
        some ⟨⟨b.genomic.span.hi, a.genomic.span.lo, Nat.le_of_lt h,
          le_trans a.genomic.span.ordered a.genomic.span.bounded⟩, h⟩
      else none

/-- An exon contributes its genomic slice in transcript orientation. -/
def bases (e : ExonProjection G Tx) (reference : Sequence G) : List Base :=
  match e.strand with
  | .plus => reference.slice e.genomic.span
  | .minus => revcomp (reference.slice e.genomic.span)

@[simp] theorem bases_length (e : ExonProjection G Tx) (reference : Sequence G) :
    (e.bases reference).length = e.cdna.span.len := by
  cases hs : e.strand <;> simp [bases, hs, e.same_len]

end ExonProjection

/-- A recursive tiling records both abutment and exact end-to-end coverage. -/
def cdnaTiles : List (ExonProjection G Tx) → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | e :: es, lo, hi => e.cdna.span.lo = lo ∧ cdnaTiles es e.cdna.span.hi hi

instance (es : List (ExonProjection G Tx)) (lo hi : Nat) : Decidable (cdnaTiles es lo hi) := by
  induction es generalizing lo with
  | nil => exact inferInstanceAs (Decidable (lo = hi))
  | cons e es ih =>
    exact @instDecidableAnd (e.cdna.span.lo = lo) (cdnaTiles es e.cdna.span.hi hi)
      (inferInstanceAs (Decidable (e.cdna.span.lo = lo))) (ih _)

/-- A mature transcript has at least one exon, in transcription order, and tiles cDNA exactly. -/
structure Transcript (G Tx : Space) where
  exons : List (ExonProjection G Tx)
  nonempty : exons ≠ []
  strand : Strand
  consistent_strand : ∀ e ∈ exons, e.strand = strand
  genomic_order : exons.Pairwise (fun a b => match strand with
    | .plus => a.genomic.span.hi ≤ b.genomic.span.lo
    | .minus => b.genomic.span.hi ≤ a.genomic.span.lo)
  cdna_tiling : cdnaTiles exons 0 Tx.length

namespace Transcript

/-- Every transcript contains an exon; an empty tiling is not a transcript. -/
theorem exons_ne_nil (t : Transcript G Tx) : t.exons ≠ [] := t.nonempty

/-- Nonempty exon regions force a positive transcript coordinate length. -/
theorem length_pos (t : Transcript G Tx) : 0 < Tx.length := by
  cases he : t.exons with
  | nil => exact False.elim (t.nonempty he)
  | cons e es =>
    have hn := e.cdna.nonempty
    have hb := e.cdna.span.bounded
    omega

/-- Transcription order already implies genomic disjointness, on either strand. -/
theorem genomic_disjoint (t : Transcript G Tx) :
    t.exons.Pairwise (fun a b => a.genomic.span.disjoint b.genomic.span) := by
  apply t.genomic_order.imp
  intro a b h
  cases hs : t.strand <;> simp only [hs] at h <;>
    simp only [Span.disjoint, Span.overlaps] <;> omega

def projectCDNA : List (ExonProjection G Tx) → Nat → Option Nat
  | [], _ => none
  | e :: es, p => match e.toCDNA p with
    | some q => some q
    | none => projectCDNA es p

def projectGenomic : List (ExonProjection G Tx) → Nat → Option Nat
  | [], _ => none
  | e :: es, p => match e.toGenomic p with
    | some q => some q
    | none => projectGenomic es p

def toCDNA (t : Transcript G Tx) (p : Nat) : Option Nat := projectCDNA t.exons p

def toGenomic (t : Transcript G Tx) (p : Nat) : Option Nat := projectGenomic t.exons p

theorem projectCDNA_none_iff (es : List (ExonProjection G Tx)) :
    projectCDNA es p = none ↔ ∀ e ∈ es, ¬ e.genomic.span.Mem p := by
  induction es with
  | nil => simp [projectCDNA]
  | cons e es ih =>
    by_cases h : e.genomic.span.Mem p
    · simp [projectCDNA, ExonProjection.toCDNA, h]
    · simp [projectCDNA, ExonProjection.toCDNA, h, ih]

theorem projectGenomic_none_iff (es : List (ExonProjection G Tx)) :
    projectGenomic es p = none ↔ ∀ e ∈ es, ¬ e.cdna.span.Mem p := by
  induction es with
  | nil => simp [projectGenomic]
  | cons e es ih =>
    by_cases h : e.cdna.span.Mem p
    · simp [projectGenomic, ExonProjection.toGenomic, h]
    · simp [projectGenomic, ExonProjection.toGenomic, h, ih]

/-- Introns and out-of-reference positions cannot project into the transcript. -/
theorem rejects_nonexonic (t : Transcript G Tx)
    (h : ∀ e ∈ t.exons, ¬ e.genomic.span.Mem p) : t.toCDNA p = none :=
  (projectCDNA_none_iff t.exons).2 h

theorem projectCDNA_some (es : List (ExonProjection G Tx))
    (h : projectCDNA es p = some q) : ∃ e ∈ es, e.toCDNA p = some q := by
  induction es with
  | nil => simp [projectCDNA] at h
  | cons e es ih =>
    simp only [projectCDNA] at h
    cases he : e.toCDNA p with
    | none =>
      rw [he] at h
      obtain ⟨e', hm, hp⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ hm, hp⟩
    | some r =>
      rw [he] at h
      cases h
      exact ⟨e, List.mem_cons_self, he⟩

theorem projectGenomic_some (es : List (ExonProjection G Tx))
    (h : projectGenomic es p = some q) : ∃ e ∈ es, e.toGenomic p = some q := by
  induction es with
  | nil => simp [projectGenomic] at h
  | cons e es ih =>
    simp only [projectGenomic] at h
    cases he : e.toGenomic p with
    | none =>
      rw [he] at h
      obtain ⟨e', hm, hp⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ hm, hp⟩
    | some r =>
      rw [he] at h
      cases h
      exact ⟨e, List.mem_cons_self, he⟩

theorem toCDNA_bounded (t : Transcript G Tx) (h : t.toCDNA p = some q) : q < Tx.length := by
  obtain ⟨e, _, he⟩ := projectCDNA_some t.exons h
  exact e.toCDNA_bounded he

theorem toGenomic_bounded (t : Transcript G Tx) (h : t.toGenomic p = some q) : q < G.length := by
  obtain ⟨e, _, he⟩ := projectGenomic_some t.exons h
  exact e.toGenomic_bounded he

theorem tiles_cover (es : List (ExonProjection G Tx)) (h : cdnaTiles es lo hi)
    (hp : lo ≤ p ∧ p < hi) : ∃ e ∈ es, e.cdna.span.Mem p := by
  induction es generalizing lo with
  | nil => simp only [cdnaTiles] at h; omega
  | cons e es ih =>
    obtain ⟨he, ht⟩ := h
    by_cases hp' : p < e.cdna.span.hi
    · exact ⟨e, List.mem_cons_self, by dsimp [Span.Mem]; omega⟩
    · obtain ⟨e', hm, hmem⟩ := ih ht ⟨by omega, hp.2⟩
      exact ⟨e', List.mem_cons_of_mem _ hm, hmem⟩

/-- Every cDNA base is backed by an exon; only genomic projection is partial. -/
theorem toGenomic_defined (t : Transcript G Tx) (hp : p < Tx.length) :
    ∃ q, t.toGenomic p = some q := by
  obtain ⟨e, hm, he⟩ := tiles_cover t.exons t.cdna_tiling ⟨Nat.zero_le _, hp⟩
  have hn : t.toGenomic p ≠ none := by
    intro h
    exact (projectGenomic_none_iff t.exons).1 h e hm he
  cases h : t.toGenomic p with
  | none => exact False.elim (hn h)
  | some q => exact ⟨q, rfl⟩

private theorem not_mem_of_disjoint (a b : Span S) (h : a.disjoint b)
    (hb : b.Mem p) : ¬ a.Mem p := by
  intro ha
  apply h
  simp only [Span.Mem] at ha hb
  simp only [Span.overlaps]
  omega

theorem tiles_start_le (es : List (ExonProjection G Tx)) (h : cdnaTiles es lo hi)
    (he : e ∈ es) : lo ≤ e.cdna.span.lo := by
  induction es generalizing lo with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨ha, ht⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · omega
    · have hm := ih ht he
      have ho := a.cdna.span.ordered
      omega

/-- Exact tiling implies that distinct cDNA pieces cannot overlap. -/
theorem tiles_disjoint (es : List (ExonProjection G Tx)) (h : cdnaTiles es lo hi) :
    es.Pairwise (fun a b => a.cdna.span.disjoint b.cdna.span) := by
  induction es generalizing lo with
  | nil => exact List.Pairwise.nil
  | cons a es ih =>
    obtain ⟨_, ht⟩ := h
    apply List.pairwise_cons.2
    constructor
    · intro b hb
      have hm := tiles_start_le es ht hb
      simp only [Span.disjoint, Span.overlaps]
      omega
    · exact ih ht

theorem projectCDNA_of_member (es : List (ExonProjection G Tx))
    (hd : es.Pairwise (fun a b => a.genomic.span.disjoint b.genomic.span))
    (he : e ∈ es) (hp : e.genomic.span.Mem p) :
    projectCDNA es p = e.toCDNA p := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨hd₁, hd₂⟩ := List.pairwise_cons.1 hd
    rcases List.mem_cons.1 he with rfl | he
    · simp [projectCDNA, ExonProjection.toCDNA, hp]
    · have hn := not_mem_of_disjoint _ _ (hd₁ e he) hp
      simpa [projectCDNA, ExonProjection.toCDNA, hn] using ih hd₂ he

theorem projectGenomic_of_member (es : List (ExonProjection G Tx))
    (hd : es.Pairwise (fun a b => a.cdna.span.disjoint b.cdna.span))
    (he : e ∈ es) (hp : e.cdna.span.Mem p) :
    projectGenomic es p = e.toGenomic p := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨hd₁, hd₂⟩ := List.pairwise_cons.1 hd
    rcases List.mem_cons.1 he with rfl | he
    · simp [projectGenomic, ExonProjection.toGenomic, hp]
    · have hn := not_mem_of_disjoint _ _ (hd₁ e he) hp
      simpa [projectGenomic, ExonProjection.toGenomic, hn] using ih hd₂ he

/-- A successful genomic projection returns to exactly its source base. -/
theorem roundtrip_genomic (t : Transcript G Tx) (h : t.toCDNA p = some q) :
    t.toGenomic q = some p := by
  obtain ⟨e, hm, he⟩ := projectCDNA_some t.exons h
  have hq := e.toCDNA_mem he
  change projectGenomic t.exons q = some p
  rw [projectGenomic_of_member t.exons (tiles_disjoint t.exons t.cdna_tiling) hm hq]
  have hp : e.genomic.span.Mem p := by
    by_contra hn
    simp [ExonProjection.toCDNA, hn] at he
  have hr := e.roundtrip_genomic hp
  simpa [he] using hr

/-- A successful cDNA projection returns to exactly its source base. -/
theorem roundtrip_cdna (t : Transcript G Tx) (h : t.toGenomic p = some q) :
    t.toCDNA q = some p := by
  obtain ⟨e, hm, he⟩ := projectGenomic_some t.exons h
  have hq := e.toGenomic_mem he
  change projectCDNA t.exons q = some p
  rw [projectCDNA_of_member t.exons t.genomic_disjoint hm hq]
  have hp : e.cdna.span.Mem p := by
    by_contra hn
    simp [ExonProjection.toGenomic, hn] at he
  have hr := e.roundtrip_cdna hp
  simpa [he] using hr

/-- Concatenate oriented exons in transcript order. -/
def spliceBases (es : List (ExonProjection G Tx)) (reference : Sequence G) : List Base :=
  es.flatMap (fun e => e.bases reference)

theorem tiles_length (es : List (ExonProjection G Tx)) (reference : Sequence G)
    (h : cdnaTiles es lo hi) : (spliceBases es reference).length + lo = hi := by
  induction es generalizing lo with
  | nil => simpa [spliceBases, cdnaTiles] using h
  | cons e es ih =>
    obtain ⟨he, ht⟩ := h
    have hl := ih ht
    have ho := e.cdna.span.ordered
    simp only [spliceBases, List.flatMap_cons, List.length_append, ExonProjection.bases_length] at *
    unfold Span.len at *
    omega

/-- Each tiled exon occupies exactly its declared relative interval within the
concatenated exon bases. Only the cDNA tiling is needed for this fact. -/
theorem spliceBases_slice_of_member (es : List (ExonProjection G Tx))
    (reference : Sequence G) (tiling : cdnaTiles es lo hi)
    (exon : ExonProjection G Tx) (member : exon ∈ es) :
    ((spliceBases es reference).drop (exon.cdna.span.lo - lo)).take exon.cdna.span.len =
      exon.bases reference := by
  induction es generalizing lo with
  | nil => simp at member
  | cons head tail ih =>
      obtain ⟨head_start, tail_tiles⟩ := tiling
      rcases List.mem_cons.1 member with rfl | member
      · simp only [spliceBases, List.flatMap_cons, head_start, Nat.sub_self, List.drop_zero]
        rw [← exon.bases_length reference, List.take_left]
      · have after_head := tiles_start_le tail tail_tiles member
        have ordered := head.cdna.span.ordered
        have drop_head : (head.bases reference).length ≤ exon.cdna.span.lo - lo := by
          rw [head.bases_length]
          dsimp [Span.len]
          omega
        have offset : exon.cdna.span.lo - lo - (head.bases reference).length =
            exon.cdna.span.lo - head.cdna.span.hi := by
          rw [head.bases_length]
          dsimp [Span.len]
          omega
        simp only [spliceBases, List.flatMap_cons, List.drop_append,
          List.drop_eq_nil_of_le drop_head, List.nil_append, offset]
        exact ih tail_tiles member

/-- Splicing produces a sequence whose length is the full cDNA coordinate space. -/
def splice (t : Transcript G Tx) (reference : Sequence G) : Sequence Tx where
  bases := spliceBases t.exons reference
  length_eq := by simpa using tiles_length t.exons reference t.cdna_tiling

/-- Slicing a mature transcript at an exon's cDNA span recovers that exon's
oriented genomic bases. -/
theorem splice_slice_exon (t : Transcript G Tx) (reference : Sequence G)
    (exon : ExonProjection G Tx) (member : exon ∈ t.exons) :
    (t.splice reference).slice exon.cdna.span = exon.bases reference := by
  simpa [Sequence.slice, splice] using
    spliceBases_slice_of_member t.exons reference t.cdna_tiling exon member

@[simp] theorem splice_length (t : Transcript G Tx) (reference : Sequence G) :
    (t.splice reference).bases.length = Tx.length := (t.splice reference).length_eq

def intronsFrom : List (ExonProjection G Tx) → List (Region G)
  | a :: b :: es => (a.intronBetween b).toList ++ intronsFrom (b :: es)
  | _ => []

def introns (t : Transcript G Tx) : List (Region G) := intronsFrom t.exons

end Transcript
end Genome
