# Prior-art check · 17 December 2026

**Target.** A single strategic voter facing $m$ unit voters splits into four or five identities of arbitrary positive integer weights. Does the group retain at least $(m+1)/(2m+1)$ of its former Shapley–Shubik value for every quota? Equivalently for the family of splits of size at most five, on the band where the original voter is always pivotal, do the unit voters together have power at most $m/(2m+1)$?

## Closest results

- [Gafni, Lavi & Tennenholtz, §6, Conjecture 6.1](https://arxiv.org/pdf/2108.09216#page=15) ([journal version](https://doi.org/10.1613/jair.1.13136)). They propose factor two for the aggregate of any number of strategic players and supply computational evidence. We treat a restricted family and use their last-voter recursion.
- [Werby, v1, 17 December 2026, Proposition 3.1, Theorem 5.1 and Question 6.1](https://hexagonmath.org/pdf/2612.03214v1#page=10) ([Zenodo record](https://doi.org/10.5281/zenodo.25287158)). This preprint proves the one-player factor-two claim through three identities, and covers other regions including sufficiently heavy identities and many identities. It explicitly asks for the stronger band inequality above starting at four identities. With seven unit voters and four twos, quota eight, each identity is below the heavy threshold of four. The general many-identity argument also does not settle this example.
- [Lasisi & Allan, Theorem 2](https://cdn.aaai.org/ocs/7776/7776-36704-1-PB.pdf). Their general lower bound for $n$ original voters and $k$ new identities is $k/\binom{n+k-1}{k-1}$ times the original power. At $n=8,k=4$ the multiplier is $4/165$, below the required $8/15$ for seven unit voters.
- [Sharp power changes under merging and splitting voters](https://zenodo.org/records/25146172) examines related pair and Banzhaf questions. [Finding a quota of least Shapley–Shubik power is NP-hard](https://zenodo.org/records/25141351) addresses a computational optimization problem. Neither supplied the required general inequality.

## Search trail and limitations

The first search preceded the proof attempt. Follow-up searches checked naming variants, closely related papers and recent deposits. Searches covered public web results, arXiv, Hexagon, OpenAlex, Crossref, DataCite, Zenodo and GitHub repository metadata, including a web query scoped to AIRR. Representative queries included the following.

- “Gafni” “Tennenholtz” “splitting”
- “false-name” “voting games”
- “false-name” “Shapley-Shubik”
- “voting games” “identities” “splitting”
- “Werby” “Gafni” “four” “five” “Question 6.1”

The initial OpenAlex queries for the first two strings returned 14 and 71 records respectively. The DataCite follow-up for “Gafni” AND “Werby” AND “voting” returned two DOI entries corresponding to the concept and specific version of Werby's work. Broad result sets were screened by title and relevance. Some sources rank rather than strictly intersect search terms. An attempted Semantic Scholar citation lookup was rate-limited and was excluded.

**Conclusion.** No earlier solution for arbitrary four- or five-part splits in this model was identified. A same-day preprint makes indexing lag particularly important. This search cannot exclude parallel work, unpublished proofs, results using other terminology, or implications of a more general theorem. Check the [latest version](https://doi.org/10.5281/zenodo.25287155) and fresh deposits again before any public priority claim.

## Update on 18 December 2026

A new check of the Zenodo versions endpoint still returned [25287158](https://zenodo.org/records/25287158) dated 17 December. The targeted Zenodo and DataCite searches for Gafni, Werby and voting and for voting games, identities and splitting did not identify a solution to Question 6.1 for four or five arbitrary weights. Web searches for the five-identity and low-quota cases likewise found no matching resolution. The new [extension](EXTENSION.md) allows an arbitrary number of strategic units. The plateau used there already appears in Werby's Proposition 4.1. His Theorem 4.3 gives proportional share on two windows. The extra low-quota calculation here covers all remaining low quotas for up to five nonunit identities. Search results can lag new work.
