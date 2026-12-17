# Pause 2026-12-17

Done: #138 merged (d7ed82c). #145 retargeted to main, CI green, approved, CLEAN at e177442. All agent work is pushed; no agents running.

Not done: #106 round 2 waits on ruling 2. #148 (#123 stage 1) waits on owner sign-off. #150 (#121 stage 1) has review changes open: pin Visual dedent, mark the two Vim-difference clamp cases, flag empty R Esc, fix audit count 3828, fix DotWF count wording. #93, #95, #96 code PRs not started.

Next: owner types "merge 145". Brief writers for #106 ruling 2, the #150 fix round and #148 stage 2 once the decision list is answered.

Open decisions: 2 #106 ruling 2 C or B [C]. 3 3R xy Esc overwrites 6 [yes]. 4 insert counts on a A I o O R [yes]. 5 CRLF clamp [keep]. 6 count on . after Visual ignored [yes]. 7 clamp edge cases A keep SPEC or B follow Vim [A]. 8 empty Replace session A keep previous change or B no-op [A]. 9 blockwise . as own issue [yes].

Briefs are in briefs/, case lists in ../signoff/. Try a PR with .claude/lead-handoff/try-pr.sh N [file] [--vim].
