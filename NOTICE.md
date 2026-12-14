# Notice: where our ideas come from

This project owes a large debt to work that is not ours, and we want to say so clearly.

## The anonymous Lean proof

On 6 December 2026, Bhargav Bhatt and János Kollár posted a page at the Institute for Advanced Study:

https://www.math.ias.edu/~bhatt/resolutions/

In their words, "a person who wishes to remain anonymous (at least for now)" sent them Lean code "for a proof of resolution of singularities and semistable reduction in positive and mixed characteristic", and authorized them to share it with the mathematical community. The code is about 4.5 million lines. They report that it compiled on their computer over several days. The page also has PDF expositions that were written entirely by an LLM reading the code. Bhatt and Kollár say plainly that they do not guarantee that those PDFs are correct or faithful to the code, and that they claim no mathematical contribution to the results.

The author of that proof is anonymous, so we cannot thank them by name. We thank them here. We also thank Bhatt and Kollár for making the material public.

## What we took from it

We started this project before that page appeared, with different routes. Those first attempts are kept in `Archive/`, and we may come back to some of them.

After 6 December 2026 we read the anonymous proof and its expositions closely, and the main line of this repository changed course because of it. The overall plan of the current proof comes from there:

- working with real seminorms on the normalized link instead of with a numerical invariant that drops under blowup;
- property (R) and the abstract patching theorem;
- frames, flows and the triple induction;
- the local inputs we call Statement M (monomialization), Statement F (approximate additive flows) and Statement C (stable charts);
- the passage from local statements to one global blowup.

In many places we reworked these ideas into our own definitions, statements and proofs. In some places our files follow the original closely, in structure, in the order of lemmas, and sometimes in wording. Those files say so in a "Source" section of their module docstring.

We also have to correct something. Some earlier changes to this repository adapted text from the anonymous proof and then reworded it, without saying where it came from. That was wrong. We are adding the credit to those files, and nothing will be reworded to hide where it came from.

## Licence

The licence in `LICENSE` (Apache 2.0) covers our own work. It does not cover the anonymous author's work and grants no rights in it. As far as we know, that work was shared with the mathematical community without a stated licence, and its author keeps every right in it. We do not redistribute their code. If you want to use it, go to the page above.

If you are the author, or you speak for them, and you would like the credit worded differently, or would like us to change or remove something, please open an issue or write to the maintainers. We will act on it.

## Other sources

- The characteristic 0 base in `base/` depends on resolutionorg/hironaka, the Lean formalization of Hironaka's theorem. See `manifests/base.yaml`.
- The mathematics of the earlier tracks and the handbook follows the published literature. Each handbook chapter lists the papers it uses.
- We use [Mathlib](https://github.com/leanprover-community/mathlib4) throughout.
