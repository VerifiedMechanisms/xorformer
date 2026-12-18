---
name: write-xorformer-chapters
description: Turn xorformer autoresearch results and proof notes into textbook chapters. Use when incorporating results into clean, rewriting theorem or definition files, sorting lemmas and corollaries, or auditing chapter order and mathematical dependencies.
---

# Write a mathematical chapter

## Establish scope

Read the requested issues, target branch, open PRs, contribution guide and agent instructions. Check the actual base revision. If an assignment is inaccessible, identify the gap and work only from independently supplied scope. Retrieve the source statements, proofs, definitions and cited dependencies. Pin source links to the revision reviewed. Distinguish equal result numbers in different folders.

Map each source claim to a chapter, its prerequisites, its role and its destination. Include assumptions, edge cases, explicit constructions, and useful alternative arguments. Look for equivalent results already proved. Keep one authoritative proof and link to it. Document any loss of generality or unresolved gap.

## Decide the order

Use the current book's numbering and links. For the seven-chapter plan, organize by the question each result answers.

1. **The model and its normal form.** What can one head contribute? Derive the admissible ratios and prove both directions with the same head count.
2. **Elementary exact results.** Which functions can we classify exactly? Use constants, one head, checkerboards and symmetric profiles.
3. **Lower bounds and their limitations.** What obstructs fewer heads? Distinguish a witness for one function from counting an entire class.
4. **Constructive upper bounds.** How does a representation produce actual heads? Track whether the construction matches values or just signs.
5. **Composition and structured families.** What survives composition? State shared statistics, error budgets or calibration assumptions explicitly.
6. **Atomic margins and sparsification.** When can we compress a score? Specify normalization, sampling error and retained margin.
7. **Separations, certificates, and open problems.** What defeats a candidate characterization? Separate proved bounds, finite verification and questions left by the argument.

Introduce prerequisites before their first proof use. If a later general method is essential earlier, extract the needed lemma or give the short argument locally. Keep an introductory tour distinct from proof order. Never force an unrelated batch into a fixed number of conclusions.

## Write the chapter

Open with a descriptive chapter heading and a blockquote beginning **Central question.** Ask one specific mathematical question. Give the main answer and a reason to care, preferably through a small example. Introduce numbered definitions in order at first use with a short explanation and links to the full conventions. Keep full definitions in one place.

Give every subsection a descriptive heading. Before its table, explain what the reader now knows, what remains to prove and the key idea. Group by conclusion. Label each row with role, number, linked result and mathematical contribution. Make the distinction visible in the proof file, index and all citations.

- Use a theorem for the main answer and a lemma for a reusable step.
- Use a proposition for a self-contained intermediate result and a corollary for a direct application. Show the substitution or short deduction.
- Retain a genuinely different construction as a worked example or refinement. Separate optional proofs from the shortest proof. For example, deduce parity by counting changes, then give Fourier orthogonality as an alternative lower bound.
- State each claim with its domain and quantifiers. Give a proof and link its direct dependencies. End the chapter by answering the opening question and motivating the next one.

## Audit the result

Check strict signs and ties, zero heads, positive denominators, coefficient admissibility, shared embeddings, constants, endpoint counts and any dimension guarantees. Keep upper and lower bounds distinct until both are proved. Keep numerical evidence separate from exact certificates. Check external theorem hypotheses and cite their sources. Label the scope of any Lean correspondence precisely.

Verify the source map, proof order, labels, links, anchor targets and incoming references after moves. Update the book, chapter and definitions indexes together. Apply the repository's gh-markdown-math skill and run its checker on changed Markdown. Inspect the rendered equations when possible. Compare the proposed diff with the intended base, then report coverage and any unverified claims. Publish only within the requested scope.
