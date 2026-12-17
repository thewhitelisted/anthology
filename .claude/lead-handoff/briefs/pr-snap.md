## What & Why

The owner ruled that the 10 MiB snapshot cap applies only to non-Markdown files. Notes are the point of the history, so a `.md` file is always snapshotted whatever its size; videos, PDFs and datasets over 10 MiB are still skipped with the existing notice. SPEC.md's snapshot cap and oversized carry-forward rules, the DESIGN.md Versions footer line and the BUILD_PLAN M5 bullet now say so. The index has no size limit either; that needs no SPEC change because the Index section never had one.

## Decisions & Risks

A very large machine-generated `.md` inside the vault will now grow history; the planned "Excluded folders" setting is the intended answer rather than a size rule. The bounded read in the cap rule still applies to the files it caps; a note is read in full.

## Verified

Docs only; every remaining 10 MiB mention was checked for consistency.
