# Five solvable subgroups in a finite group with trivial solvable radical

## Original statement

Let $G$ be a finite group with trivial solvable radical. For any five solvable subgroups $H_1,\ldots,H_5$ of $G$, do there exist $x_1,\ldots,x_5\in G$ such that $\bigcap_{i=1}^5 x_i^{-1}H_i x_i=\{1\}$?

## Source or original work

M. Anagnostopoulou-Merkouri and T. C. Burness posed the question and formulated it as a bound on the regularity number for solvable subgroups. They proved a stronger bound for almost simple groups with sporadic socle.

## Definitions and assumptions

The only solvable normal subgroup of $G$ is the trivial subgroup. Subgroups may repeat. Each conjugator can be chosen independently after all five subgroups are given.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka Notebook Problem 21.4

https://raw.githubusercontent.com/vibemathing/problem-um-kou-21.4-kourovka-notebook-problem-21.4-819c80f8/6c19416e7601ac5a963ee89d892b3f6cd9f5ff60/problem-library/records/canonical-problems.jsonl

File SHA-256: fa50b04dc3529f7e09be02e31024a174403f93e50f7dd22e4c5e6af934a2c227

Kourovka Notebook Problem 21.4, canonical problem record, line 1, statement.text, version 1

Let $G$ be a finite group with trivial solvable radical and let $H_1,\ldots,H_5$ be solvable subgroups of $G$. Then do there always exist elements $x_i\in G$ such that $\bigcap_i H_i^{x_i}=1$?
