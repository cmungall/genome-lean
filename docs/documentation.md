# Building and extending the documentation

The documentation combines [doc-gen4](https://github.com/leanprover/doc-gen4)
API reference pages with [Verso](https://github.com/leanprover/verso) tutorials.
Both tools are pinned to the library's Lean 4.24.0 toolchain in a separate
`docbuild/` Lake package. The root package does not depend on documentation tools.

## Read locally

After installing elan, just, Python 3, and a C compiler:

```sh
just cache
just docs-serve
```

Open <http://localhost:8000>. To use another port, run `just docs-serve 8001`.
The first build compiles the documentation tools and generates reference pages
for imported dependencies as well as our own modules. Subsequent builds reuse
the compiled tools and API outputs. Removing a source module or changing pinned
dependencies resets the API output so deleted declarations cannot remain in its
search index. Tutorial HTML is regenerated each time.

`just docs` builds without starting a server. The assembled site is in
`.lake/site/`: tutorials under `tutorials/`, API reference under `api/`.
Serve this directory over HTTP; opening the files directly does not support all
interactive features. All generated files and dependencies remain under `.lake/`.

The Documentation GitHub Actions workflow builds and checks the site and uploads
a `documentation` artifact. It does not publish a public site. Download and
extract the artifact, then run `python3 -m http.server --bind 127.0.0.1` from the
extracted directory to read it locally.

## Tutorial sources

- `docbuild/Tutorials/Introduction.lean`: reading definitions, propositions,
  computations, and proofs.
- `docbuild/Tutorials/Genome.lean`: coordinates, length-indexed DNA, splicing,
  and a synonymous variant.
- `docbuild/Tutorials/Biochemistry.lean`: ATP hydrolysis, exact stoichiometry,
  and failures of atom or charge conservation.

Tutorials use the library and its existing examples directly. Verso checks the
Lean blocks and expected outputs while building; the HTML includes semantic
highlighting, hover information, and proof states.

## Keep tutorials checked

Add new chapters to `docbuild/Tutorials.lean`. Use checked `lean` blocks for code
that demonstrates the library, and give demonstrated propositions unique theorem
names. Named declarations are retained for the proof-dependency audit; anonymous
`example` declarations are not and the source policy rejects them. Discarded
block environments (`-keep`) and expected-error blocks (`+error`) are also
rejected. Prose, comments, docstrings, and expected output remain free to discuss
these constructs. Reuse existing fixtures instead of copying their data.

Run `just docs-test` while editing and `just docs` before submitting changes.
The documentation check discovers and builds every first-party Lean module in
`docbuild/`, then audits their declarations and proof dependencies under the same
allowed standard principles as the core library. The ordinary `just test` still
checks the core and scans documentation sources for forbidden proof constructs.
Both checks are required in CI. Site assembly also checks local tutorial links.

When upgrading Lean, update both toolchain files and the doc-gen4/Verso release
revisions together, then refresh `docbuild/lake-manifest.json`. Keep the root
dependency lockfile unchanged unless intentionally upgrading the library too.
