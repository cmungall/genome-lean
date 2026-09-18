import VersoManual
import Tutorials

open Verso.Genre.Manual

def tutorialConfig : Config where
  emitTeX := false
  emitHtmlSingle := false
  emitHtmlMulti := true
  htmlDepth := 1
  sourceLink := some "https://github.com/cmungall/genome-lean"
  issueLink := some "https://github.com/cmungall/genome-lean/issues"

def main := manualMain (%doc Tutorials) (config := tutorialConfig)
