# Automated code review

[Claude Code Review](../.github/workflows/claude-code-review.yml) follows the
workflow in [linkml-term-validator](https://github.com/linkml/linkml-term-validator/blob/main/.github/workflows/claude-code-review.yml):
`anthropics/claude-code-action@v1`, OAuth authentication, and progress comments
on pull requests. The reviewer is configured with `--model claude-fable-5-1`,
the explicit [Claude Fable 5.1 model ID](https://code.claude.com/docs/en/model-config#work-with-fable).
It requires Claude Code 2.1.257 or newer; the inspected action v1 installs
2.1.274. The authenticating account must have access to that model.

## Repository setup

1. Install or grant the [Claude GitHub App](https://github.com/apps/claude) access
   to `cmungall/genome-lean`. The action uses the app token to post PR comments.
2. Add the Actions repository secret `CLAUDE_CODE_OAUTH_TOKEN`. Generate a token
   with `claude setup-token`, then add it through
   [the repository's Actions secrets settings](https://github.com/cmungall/genome-lean/settings/secrets/actions).
   An existing secret on another repository is not automatically available here.

See the upstream [authentication setup guide](https://github.com/anthropics/claude-code-action/blob/v1/docs/setup.md).
The workflow must match the version on the default branch. The app skips a PR
that adds or changes the workflow, including dependent PRs carrying the change,
until it is merged. GitHub can show this skipped review as a successful job;
check the log for workflow-validation warnings before treating it as a review.

## Behavior

Reviews run on non-draft, same-repository PRs when opened, updated, reopened, or
marked ready for review. Fork PRs are skipped because they cannot access the
OAuth secret. A new push cancels an older review for the same PR, and the action
reuses a review comment while allowing inline findings. Checkout retains the
job's read-only Git credential so the action can fetch the PR branch from this
private repository; checkout removes that credential during job cleanup.

The reviewer inspects source, documentation, and existing CI results. File-edit
and shell tools are disabled. It does not execute the build or replace Lean's
proof checking: the separate Lean proofs workflow continues to run `just test`.
Feedback focuses on biological meaning, theorem strength, boundary cases,
stoichiometry, and verification coverage as well as ordinary implementation bugs.
