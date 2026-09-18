import VersoManual
import Tutorials.Introduction
import Tutorials.Genome
import Tutorials.Biochemistry

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "GenomeLean tutorials" =>
%%%
shortTitle := "GenomeLean"
tag := "tutorials"
%%%

GenomeLean describes biological objects together with precise statements about
them. These tutorials introduce the Lean notation, then work through genomic
coordinates and exact reaction balance. They assume familiarity with biology,
not with theorem proving.

The Lean code blocks are checked when this manual is built. Named theorems in
the tutorials are also included in the documentation proof audit. The generated
[API reference](../api/index.html) lists the library declarations and their
docstrings; this manual explains how to use them.

Start with the introduction, or go directly to the domain you need. Genomics
and biochemistry are separate top-level namespaces and public imports.

{include 1 Tutorials.Introduction}

{include 1 Tutorials.Genome}

{include 1 Tutorials.Biochemistry}
