import Canon.GroupTheory.Coxeter.Exchange
import Canon.RepresentationTheory.Hecke.Iwahori

noncomputable section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

omit [CommRing R] in
/-- Parameters agree on conjugate simple reflections: the field `conj` gives it along an edge
with `m` odd, and the odd-path lemma joins conjugate simple reflections by such edges.
See more: Nuida, Centralizers of reflections and reflection-independence of Coxeter groups,
arXiv:math/0602165, Definition 2.8, Proposition 2.9 (with Bourbaki IV §1 Ex. 3). -/
theorem params_eq_of_isConj {i j : B} (h : IsConj (cs.simple i) (cs.simple j)) :
    p.a i = p.a j ∧ p.b i = p.b j := by
  have hp := cs.reflTransGen_odd_of_isConj h
  clear h
  induction hp with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ ho ih => exact ⟨ih.1.trans (p.conj _ _ ho).1, ih.2.trans (p.conj _ _ ho).2⟩

omit [CommRing R] in
/-- If `s_i w = w s_j`, the parameters of `i` and `j` agree (`s_j = w⁻¹ s_i w`). -/
theorem params_eq_of_simple_mul_eq {w : W} {i j : B}
    (e : cs.simple i * w = w * cs.simple j) : p.a i = p.a j ∧ p.b i = p.b j :=
  cs.params_eq_of_isConj p (isConj_iff.mpr ⟨w⁻¹, by
    rw [inv_inv, mul_assoc, e, ← mul_assoc, inv_mul_cancel, one_mul]⟩)

/-- `T_s δ_w = δ_{sw}` when `ℓ(sw) = ℓ(w) + 1`. -/
theorem iwahoriHeckeOperator_single_of_length {w : W} {i : B}
    (h : cs.length (cs.simple i * w) = cs.length w + 1) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) = Finsupp.single (cs.simple i * w) 1 := by
  have hd : ¬ cs.IsLeftDescent w i := by
    rw [IsLeftDescent, h]
    exact Nat.not_lt.mpr (Nat.le_succ _)
  rw [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, if_neg hd]

/-- `T_s δ_w = a_s δ_w + b_s δ_{sw}` when `ℓ(sw) + 1 = ℓ(w)`. -/
theorem iwahoriHeckeOperator_single_of_length_add {w : W} {i : B}
    (h : cs.length (cs.simple i * w) + 1 = cs.length w) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) =
      p.a i • Finsupp.single w 1 + p.b i • Finsupp.single (cs.simple i * w) 1 := by
  have hd : cs.IsLeftDescent w i := by
    rw [IsLeftDescent, ← h]
    exact Nat.lt_succ_self _
  rw [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, if_pos hd]

/-- `T_ω δ_1 = δ_{π ω}` for `ω` reduced: the factors act in order, each raising the length.
Original citation: Humphreys, Reflection groups and Coxeter groups.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, proof of Theorem 1.3.1. -/
theorem word_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    (cs.iwahoriHeckeWord p ω : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil =>
    rw [iwahoriHeckeWord, List.map_nil, List.prod_nil, OneMemClass.coe_one,
      Module.End.one_apply, wordProd_nil]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := hω.drop 1
    have hlen : cs.length (cs.simple i * cs.wordProd ω) = cs.length (cs.wordProd ω) + 1 := by
      have h := hω.eq
      rw [wordProd_cons, List.length_cons] at h
      rw [h, hω'.eq]
    have hcons : cs.iwahoriHeckeWord p (i :: ω) =
        cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeWord p ω := by
      rw [iwahoriHeckeWord, iwahoriHeckeWord, List.map_cons, List.prod_cons]
    rw [hcons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    change cs.iwahoriHeckeOperator p i _ = _
    rw [cs.iwahoriHeckeOperator_single_of_length p hlen, wordProd_cons]

/-- `T_w δ_1 = δ_w`: the standing `T_w` is the word of a reduced expression of `w`. -/
theorem iwahoriHeckeStandard_apply_single_one (w : W) :
    (cs.iwahoriHeckeStandard p w : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single w 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced w)
  exact (cs.word_apply_single_one p _ h.1).trans (congrArg (Finsupp.single · 1) h.2.symm)

/-- The quadratic relation on `R[W]`: `T_s ∘ T_s = a_s T_s + b_s`, checked on each `δ_w`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1, (1.3.2)-(1.3.3) and
proof; Riche, Lectures on modular representation theory of reductive algebraic groups, Definition
4.1. -/
theorem iwahoriHeckeOperator_mul_self (i : B) :
    cs.iwahoriHeckeOperator p i * cs.iwahoriHeckeOperator p i =
      p.a i • cs.iwahoriHeckeOperator p i + p.b i • (1 : Module.End R (W →₀ R)) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  show cs.iwahoriHeckeOperator p i (cs.iwahoriHeckeOperator p i (Finsupp.single w 1)) =
    p.a i • cs.iwahoriHeckeOperator p i (Finsupp.single w 1) + p.b i • Finsupp.single w 1
  rcases cs.length_simple_mul w i with h | h
  · have h' : cs.length (cs.simple i * (cs.simple i * w)) + 1 = cs.length (cs.simple i * w) := by
      rw [cs.simple_mul_simple_cancel_left]
      omega
    rw [cs.iwahoriHeckeOperator_single_of_length p h,
      cs.iwahoriHeckeOperator_single_of_length_add p h', cs.simple_mul_simple_cancel_left]
  · have h' : cs.length (cs.simple i * (cs.simple i * w)) = cs.length (cs.simple i * w) + 1 := by
      rw [cs.simple_mul_simple_cancel_left]
      omega
    rw [cs.iwahoriHeckeOperator_single_of_length_add p h, map_add, map_smul, map_smul,
      cs.iwahoriHeckeOperator_single_of_length_add p h,
      cs.iwahoriHeckeOperator_single_of_length p h', cs.simple_mul_simple_cancel_left]

/-- The quadratic relation in `H`: `T_s T_s = a_s T_s + b_s · 1`, any parameters `p`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1, (1.3.2)-(1.3.3) and
proof; Riche, Lectures on modular representation theory of reductive algebraic groups, Definition
4.1. -/
theorem _root_.IwahoriStandardBasis.iwahoriHeckeGenerator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + p.b i • 1 :=
  Subtype.ext (cs.iwahoriHeckeOperator_mul_self p i)

section WordIndep

variable {cs p}
variable (hW : ∀ ω : List B, cs.IsReduced ω →
  cs.iwahoriHeckeWord p ω = cs.iwahoriHeckeStandard p (cs.wordProd ω))
include hW

/-- `T_{s_i}` is the generator, if `T_ω` does not depend on the reduced word `ω`. -/
theorem iwahoriHeckeStandard_simple_of_wordIndep (i : B) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i := by
  have hr : cs.IsReduced [i] := by
    show cs.length (cs.wordProd [i]) = [i].length
    rw [cs.wordProd_singleton, cs.length_simple, List.length_singleton]
  have h := hW [i] hr
  rw [cs.wordProd_singleton] at h
  rw [← h, iwahoriHeckeWord, List.map_singleton, List.prod_singleton]

/-- `T_w T_{w'} = T_{ww'}` when lengths add, if `T_ω` does not depend on the reduced word: the
concatenation of reduced words of `w` and `w'` is a reduced word of `ww'`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1, (1.3.2)-(1.3.3) and
proof; Riche, Lectures on modular representation theory of reductive algebraic groups, Definition
4.1. -/
theorem iwahoriHeckeStandard_mul_of_length_of_wordIndep (w w' : W)
    (hl : cs.length (w * w') = cs.length w + cs.length w') :
    cs.iwahoriHeckeStandard p w * cs.iwahoriHeckeStandard p w' =
      cs.iwahoriHeckeStandard p (w * w') := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨ω', hω', rfl⟩ := cs.exists_isReduced w'
  have hω₁ : cs.length (cs.wordProd ω) = ω.length := hω
  have hω₁' : cs.length (cs.wordProd ω') = ω'.length := hω'
  have hr : cs.IsReduced (ω ++ ω') := by
    show cs.length (cs.wordProd (ω ++ ω')) = (ω ++ ω').length
    rw [cs.wordProd_append, hl, List.length_append, hω₁, hω₁']
  rw [← hW ω hω, ← hW ω' hω', ← cs.wordProd_append, ← hW _ hr]
  simp only [iwahoriHeckeWord, List.map_append, List.prod_append]

/-- `T_s T_w = a_s T_w + b_s T_{sw}` when `ℓ(sw) < ℓ(w)`, if `T_ω` does not depend on the reduced
word: `T_w = T_s T_{sw}` and `T_s² = a_s T_s + b_s`.
See more: Schmidt, Generic pro-p Hecke algebras, arXiv:1801.00353, Theorem 1.3.1, (1.3.2)-(1.3.3) and
proof; Riche, Lectures on modular representation theory of reductive algebraic groups, Definition
4.1. -/
theorem iwahoriHeckeStandard_simple_mul_of_wordIndep (i : B) (w : W)
    (hd : cs.IsLeftDescent w i) :
    cs.iwahoriHeckeStandard p (cs.simple i) * cs.iwahoriHeckeStandard p w =
      p.a i • cs.iwahoriHeckeStandard p w +
        p.b i • cs.iwahoriHeckeStandard p (cs.simple i * w) := by
  have hd' : cs.length (cs.simple i * w) < cs.length w := hd
  have hm := iwahoriHeckeStandard_mul_of_length_of_wordIndep hW (cs.simple i) (cs.simple i * w)
    (by rw [cs.simple_mul_simple_cancel_left, cs.length_simple]
        rcases cs.length_simple_mul w i with h | h <;> omega)
  rw [cs.simple_mul_simple_cancel_left] at hm
  rw [← hm, ← mul_assoc, iwahoriHeckeStandard_simple_of_wordIndep hW i,
    IwahoriStandardBasis.iwahoriHeckeGenerator_mul_self cs, add_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul]

end WordIndep

end CoxeterSystem
