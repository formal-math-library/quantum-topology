/-
The trivalent vertices of recoupling theory as morphisms of modules of quantum `sl₂`.
-/
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Published3.QuantumSl2.DiagramFunctor
import Canon.Published3.QuantumSl2.WeylSummand
import Canon.Published3.TemperleyLieb.TrivalentVertex

/-!
# Trivalent vertices of modules of quantum `sl₂`

Let `V` be the two-dimensional module of quantum `sl₂` and `V_n` the module of highest weight `n`, a
direct summand of `V^{⊗n}`. A trivalent vertex with legs of the colours `a`, `b` and `c` is a
combination of crossingless diagrams, so it acts on the tensor powers of `V`. Between the summands
it is a morphism from `V_c` to `V_a ⊗ V_b` or, read downwards, from `V_a ⊗ V_b` to `V_c`.

* `Published3.QuantumSl2.weylVertex`: the morphism from `V_c` to `V_a ⊗ V_b`.
* `Published3.QuantumSl2.weylCovertex`: the morphism from `V_a ⊗ V_b` to `V_c`.
-/

noncomputable section

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory
open CategoryTheory.Semisimple (tensorPowAddIso)
open _root_.QuantumSl2 (TiltingCat)
open QuantumGroup (qInt)

universe u

variable {k : Type u} [Field k] (q : kˣ) {a b c : ℕ}
  (ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → qInt q (j : ℤ) ≠ 0)
  (hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → qInt q (j : ℤ) ≠ 0)
  (hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → qInt q (j : ℤ) ≠ 0)

/-- The trivalent vertex with legs of the colours `a`, `b` and `c`, as a morphism of tilting modules
from `V_c` to `V_a ⊗ V_b`: the inclusion of `V_c` into `V^{⊗c}`, followed by the vertex of
recoupling theory from `c` to `a + b` strands and by the projection of `V^{⊗(a + b)}` onto
`V_a ⊗ V_b`. It is zero when the triple of colours is not admissible.

See more: crane-kauffman-yetter-state-sum p.6
Original citation: Carter, Flath, Saito, The Classical and Quantum 6j-symbols.
See more: standard notion (Andersen, Stroppel and Tubbenhauer, Cellular structures using U_q-tilting modules,
arXiv:1503.00224, Definition 4.8)
Convention: the usual vertex is a combination of diagrams; here it acts on tensor powers of the fundamental module, where a leg of colour `n`, `n` strands with a Jones–Wenzl idempotent, becomes the summand `V_n`. The leg `c` is the source of the morphism; `q` is `A ^ 2` for the usual `A`. -/
def weylVertex : tiltingWeyl q c hc ⟶ tiltingWeyl q a ha ⊗ tiltingWeyl q b hb :=
  (weylSummand q c hc).i ≫ (diagramFunctor q).map (Recoupling.vertex k _ a b c) ≫
    (tensorPowAddIso (TiltingCat.fundamental q) a b).hom ≫
      ((weylSummand q a ha).r ⊗ₘ (weylSummand q b hb).r)

/-- The trivalent vertex with legs of the colours `a`, `b` and `c` read downwards, as a morphism of
tilting modules from `V_a ⊗ V_b` to `V_c`: the inclusion of `V_a ⊗ V_b` into `V^{⊗(a + b)}`,
followed by the reflected vertex of recoupling theory from `a + b` to `c` strands and by the
projection of `V^{⊗c}` onto `V_c`. It is zero when the triple of colours is not admissible.

See more: crane-kauffman-yetter-state-sum p.6
Original citation: Carter, Flath, Saito, The Classical and Quantum 6j-symbols.
See more: standard notion (Andersen, Stroppel and Tubbenhauer, Cellular structures using U_q-tilting modules,
arXiv:1503.00224, Definition 4.8)
Convention: the source's vertex is a combination of diagrams; here it acts on tensor powers of the fundamental module, where a leg of colour `n`, `n` strands with a Jones–Wenzl idempotent, becomes the summand `V_n`. The leg `c` is the target of the morphism; `q` is `A ^ 2` for the source's `A`. -/
def weylCovertex : tiltingWeyl q a ha ⊗ tiltingWeyl q b hb ⟶ tiltingWeyl q c hc :=
  ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) ≫
    (tensorPowAddIso (TiltingCat.fundamental q) a b).inv ≫
      (diagramFunctor q).map (Recoupling.covertex k _ a b c) ≫ (weylSummand q c hc).r

end Published3.QuantumSl2
