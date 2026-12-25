---
title: Markdown showcase
tags: [anthology, showcase]
aliases: [Everything Note]
---
# Heading 1
## Heading 2
### Heading 3
#### Heading 4
##### Heading 5
###### Heading 6

Setext heading
==============

Setext subheading
-----------------

## Inline

Plain text with *italic*, _italic_, **bold**, __bold__, ***bold italic***, ~~strikethrough~~ and `inline code`.
Nested: **bold with *italic* inside** and *italic with **bold** inside*.
Intraword: snake_case_stays_plain but foo*bar*baz emphasises.
Word selection: _italic_, _snake_case_ and snake_case.
Deep nesting: ***bold italic* then bold** and **bold *both _still both_ both* bold** and ___all three___.
Inside emphasis: **bold around #tag, `code`, $x^2$ and @due(2026-12-15) prose** and *italic around #m3*.
Link labels: [plain *italic* **bold** label](notes/target.md) and **[bold link](notes/target.md)**.
*Italic that runs across
a soft line break* and back to plain.
Escapes: \*not italic\*, \# not a tag, \`not code\`.

Links: [inline link](notes/target.md), [with title](https://example.com "Title"), <https://example.com>, <someone@example.com>, [[Wiki Link]], [[Wiki Link|alias]], [reference link][ref].

Images: ![alt text](images/pic.png) and ![[Embedded Note]]

Math inline: $E = mc^2$ and $\sum_{i=1}^{n} i = \frac{n(n+1)}{2}$.

Tags: #project #nested/tag #m3 and _see #foo_ in emphasis.

Hard line break with two spaces  
next line. Backslash break\
next line.

[ref]: https://example.com/reference

## Tasks and pills

- [ ] Open task
- [x] Done task @done(2026-12-13)
- [-] Cancelled task
- [ ] Due today @due(2026-12-14) !high #m3
- [ ] Due tomorrow @due(2026-12-15) !med
- [ ] Overdue @due(2026-12-10) !low
- [ ] Scheduled later this year @sched(2026-12-28)
- [ ] Next year @due(2027-01-05)
- [ ] Past year @due(2025-06-01)
- [ ] Weekly @sched(2026-12-14) @every(1w)
- [ ] After completion @after(2w)
- [ ] Monthly and yearly @every(1m) @every(1y)
- [ ] Invalid date @due(2026-02-30) and invalid repeat @every(0w)
- [ ] More invalid tokens @sched(fri) @due(2026-12-5) @every(02w) @after(1x) @every(1w1d) @due()
- [ ] Unknown names stay plain text @foo(x) and @schedule(2026-12-20)
- [ ] Half-typed tokens are never red @due(2026-12-
- [ ] **Bold task around a pill @due(2026-12-15) !high #m3 and an invalid @every(0w) token** stays bold
- [ ] *Italic task with @sched(2026-12-28) and a bad @due(2026-02-30) inside* stays italic
- [x] Done with a completion date from last year @done(2025-11-02)
- [x] Done today with an invalid completion date @done(2026-02-30) @due(2026-12-14)
- [x] A long done line with an invalid token in the middle @every(0w) so the strikethrough must run through the wavy red token and keep going across the wrap
- [ ] A long task line that wraps across several visual lines so you can check pill placement, strikethrough and caret movement at the wrap @due(2026-12-20) #wrap
- [x] A long done task line that wraps across several visual lines so the strikethrough must stay one continuous line per visual line @due(2026-12-01) #done
  - [ ] Indented subtask @due(2026-12-16)
    - [ ] Deeper subtask
* [ ] Star marker task
+ [ ] Plus marker task
1. [ ] Ordered task
2. [x] Ordered done task

- [ ] Task whose continuation line holds tokens
  @due(2026-12-15) !high and @every(0w) stay plain text on this indented line
- [ ] Task with a lazy continuation
@due(2026-02-30) !low on this lazy line stays plain, never a pill or red

## Lists

- Bullet one
- Bullet two
  - Nested bullet
    - Deeper bullet
* Star bullet
+ Plus bullet

1. First
2. Second
   1. Nested ordered
   2. Nested ordered
3. Third

## Quotes

> A blockquote with **bold** and a #tag.
> Second line of the same quote.
>
> > Nested quote level two.
>
> - [ ] Task inside a quote @due(2026-12-14)
> - Bullet inside a quote

Lazy continuation:
> first quoted line
continued lazily without a marker

Quoted indented marker, press enter right after the prefix:

>     - bar

## Line toggles

Select the outline and press the task toggle:

Groceries
	Milk
	Eggs

The same outline indented with four spaces:

Groceries
    Milk
    Eggs

Press the bullet toggle on the second line; nothing changes:

foo
<span x>

Press the task toggle on the first line; it becomes the heading a, and pressing again changes nothing:

- [ ] a
- 

## Code

```rust
fn main() {
    println!("fenced code with *no* formatting #notatag @due(2026-12-14)");
}
```

~~~
tilde fence
~~~

    indented code block

## Display math

$$
\int_0^1 x^2 \, dx = \frac{1}{3}
$$

## Table

| Left | Centre | Right |
| :--- | :----: | ----: |
| a    | **b**  | `c`   |
| #tag | $x^2$  | [link](x.md) |

## Rules

---
***
___

## HTML

<div>raw html block</div>

Inline <kbd>Cmd</kbd>+<kbd>S</kbd> html.

## Footnotes

Text with a footnote.[^1]

[^1]: The footnote body.

## Edge cases

Empty emphasis ** and lone * star and _ underscore.
Unicode: café, naïve, 日本語, emoji 🎉, RTL שלום.
Very long word: Pneumonoultramicroscopicsilicovolcanoconiosis_and_then_some_more_to_force_wrapping_behaviour_here
