## What & Why

Adds `tests/fixtures/showcase.md`, one note that exercises every rendering case the editor has or will have: frontmatter, all heading levels, emphasis and escapes, links of every kind, inline and display math, tags, every task state and pill type including invalid tokens and long wrapped lines, nested lists and quotes, code blocks, tables, rules, HTML, footnotes and Unicode edge cases. The owner wants to judge the finished UI against a single document, so the BUILD_PLAN "MVP done" line now also requires the owner's sign-off on this note opened in the app.

## Decisions & Risks

The fixture sits under `tests/fixtures`, which the house rules already allow for test data. Several constructs in it (tables, footnotes, HTML, setext headings, styled bold and italic) do not render yet; that is intended, since the note marks the target, not the current state. It should grow as features land and never lose a case.

## Verified

House-rule check run locally on the branch; CI runs the full suite. No code changes.
