import Base
import ./Genome/Seq.bend as S
import ./Genome/Variant.bend as V
import ./Genome/Examples/ToyTranscript.bend as Toy
import ./Biochemistry.bend as B
import ./Biochemistry/Examples/ATPHydrolysis.bend as ATP

def showMature(seq: Maybe<&2, S.Sequence>) -> IO(Unit):
  match seq:
    case None{}: IO.die(Unit, 1, "Invalid toy transcript")
    case Some{s}: IO.print("Toy cDNA: " ++ S.show(S.sequenceBases(s)))

def showEffect(effect: Maybe<&2, V.CodingEffect>) -> IO(Unit):
  match effect:
    case Some{V.Synonymous{}}: IO.print("Genomic position 9 T>C: synonymous")
    case _: IO.die(Unit, 1, "Unexpected toy coding effect")

def main() -> IO(Unit):
  do IO<Unit>:
    showMature(Toy.mature())
    showEffect(Toy.effect())
    IO.print("ATP hydrolysis balanced: " ++ Bool.show(B.checkBalance(ATP.catalog(), ATP.hydrolysis())))
