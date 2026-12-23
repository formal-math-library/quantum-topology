import Canon.Published3.PlanarAlgebra.ShadedIso
import Canon.Published3.TemperleyLieb.Bending.Sanity
import Canon.PlanarAlgebra.Shaded.TemperleyLieb.Sanity
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.PathGraph

/-!
# Tests for isomorphisms of shaded planar algebras

Isomorphism is an equivalence relation, the bijective homomorphisms of planar ∗-algebras are
isomorphisms, and isomorphic planar algebras have the same loop values. So the planar algebras
`TL(δ)` for different `δ` are not isomorphic, while `TL(δ)` is isomorphic to its dual. The boxes of
a Temperley–Lieb planar algebra are multiplied like the elements of the Temperley–Lieb algebra;
unit, generators and the inclusion of `n` strands in `n + 1` strands correspond.
-/

namespace Published3.ShadedIsoSanity

open ShadedPlanar TemperleyLiebB

universe u v w

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {Q : Colour → Type v} [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)]
  {R : Colour → Type w} [∀ c, AddCommGroup (R c)] [∀ c, Module ℂ (R c)]
  {O : Operations P} {O' : Operations Q} {O'' : Operations R} {δ δ' : ℝ}

/-! ### Isomorphisms -/

/-- Every planar algebra is isomorphic to itself. -/
theorem nonempty_refl (O : Operations P) : Nonempty (ShadedPlanarIso O O) :=
  ⟨⟨fun _ => LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem exists_symm (Φ : ShadedPlanarIso O O') :
    ∃ Ψ : ShadedPlanarIso O' O, ∀ c, Ψ.toEquiv c = (Φ.toEquiv c).symm := by
  refine ⟨⟨fun c => (Φ.toEquiv c).symm, fun T x => ?_⟩, fun _ => rfl⟩
  rw [LinearEquiv.symm_apply_eq, Φ.map_act]
  simp

/-- Isomorphisms can be composed. -/
theorem exists_trans (Φ : ShadedPlanarIso O O') (Ψ : ShadedPlanarIso O' O'') :
    ∃ Θ : ShadedPlanarIso O O'', ∀ c, Θ.toEquiv c = (Φ.toEquiv c).trans (Ψ.toEquiv c) := by
  refine ⟨⟨fun c => (Φ.toEquiv c).trans (Ψ.toEquiv c), fun T x => ?_⟩, fun _ => rfl⟩
  rw [LinearEquiv.trans_apply, Φ.map_act, Ψ.map_act]
  rfl

/-- A bijective homomorphism of planar ∗-algebras is an isomorphism of planar algebras. -/
theorem exists_of_isStarHom {Φ : ∀ c, P c →ₗ[ℂ] Q c} (h : IsStarHom O O' Φ)
    (hb : ∀ c, Function.Bijective (Φ c)) :
    ∃ Ψ : ShadedPlanarIso O O', ∀ c x, Ψ.toEquiv c x = Φ c x :=
  ⟨⟨fun c => LinearEquiv.ofBijective (Φ c) (hb c), fun T x => h.1 T x⟩, fun _ _ => rfl⟩

/-- Isomorphic planar algebras have the same loop value. -/
theorem hasLoopValue (Φ : ShadedPlanarIso O O') {a : ℂ} (h : HasLoopValue O a) :
    HasLoopValue O' a := by
  intro ι X Y T T' u v p h₁ h₂ x
  have e := congrArg (Φ.toEquiv Y) (h T T' u v p h₁ h₂ fun i => (Φ.toEquiv (X i)).symm (x i))
  rw [map_smul, Φ.map_act, Φ.map_act] at e
  simpa using e

/-- The Temperley–Lieb planar algebras with different loop values are not isomorphic. -/
theorem eq_of_iso (Φ : ShadedPlanarIso (temperleyLieb δ) (temperleyLieb δ')) : δ = δ' := by
  have h : HasLoopValue (temperleyLieb δ') (δ : ℂ) :=
    hasLoopValue Φ (TemperleyLiebSanity.isPlanarStarAlgebra_hasLoopValue δ).2
  have h' : HasLoopValue (temperleyLieb δ') (δ' : ℂ) :=
    (TemperleyLiebSanity.isPlanarStarAlgebra_hasLoopValue δ').2
  let T : Picture (Empty.elim : Empty → Colour) (false, 0) :=
    ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩
  have e := (h (Picture.empty false) T [] [] 0 rfl rfl nofun).symm.trans
    (h' (Picture.empty false) T [] [] 0 rfl rfl nofun)
  have e' := DFunLike.congr_fun e (Diagram.id 0)
  change (δ : ℂ) * (Finsupp.single (Diagram.id 0) (1 : ℂ) : Diagram 0 0 →₀ ℂ) (Diagram.id 0) =
    δ' * (Finsupp.single (Diagram.id 0) (1 : ℂ) : Diagram 0 0 →₀ ℂ) (Diagram.id 0) at e'
  rw [Finsupp.single_eq_same, mul_one, mul_one] at e'
  exact Complex.ofReal_injective e'

/-- `TL(δ)` is isomorphic to its dual, in which shaded and unshaded regions are exchanged. -/
theorem nonempty_dual (δ : ℝ) :
    Nonempty (ShadedPlanarIso (temperleyLieb δ).dual (temperleyLieb δ)) := by
  refine ⟨⟨fun c => LinearEquiv.refl ℂ (Diagram 0 (2 * c.2) →₀ ℂ), fun {ι X Y} T x => ?_⟩⟩
  refine boxEmb_injective (2 * Y.2) ?_
  exact ((boxModel_dual_temperleyLieb δ).act_eq T x).trans
    ((boxModel_temperleyLieb δ).act_eq T x).symm

/-! ### The boxes of a Temperley–Lieb planar algebra -/

/-- An isomorphism with `TL(δ)` computes the planar algebra in the calculus of boxes. -/
theorem isBoxModel (Φ : ShadedPlanarIso O (temperleyLieb δ)) :
    BoxModel O δ fun c => boxEmb (2 * c.2) ∘ₗ (Φ.toEquiv c).toLinearMap where
  injective c := (boxEmb_injective _).comp (Φ.toEquiv c).injective
  range_eq _ := LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  act_eq T z := (congrArg (boxEmb _) (Φ.map_act T z)).trans
    ((boxModel_temperleyLieb δ).act_eq T fun i => Φ.toEquiv _ (z i))

/-- Bending the points of a box to two edges and back up gives the box. -/
theorem boxEmb_eq_bendBox {n : ℕ} (h : 0 + 2 * n = n + n) (v : Diagram 0 (2 * n) →₀ ℂ) :
    boxEmb (2 * n) v = bendBox n (Finsupp.domLCongr (R := ℂ) (TemperleyLieb.bend h) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
  | single D r =>
    have key {a b : ℕ} (h : 0 + a = 0 + b) (D : Diagram 0 a) :
        boxEmb a (Finsupp.single D r) = boxEmb b (Finsupp.single (TemperleyLieb.bend h D) r) := by
      obtain rfl : a = b := by omega
      rw [TemperleyLieb.BendingSanity.bend_refl]
    have e : (TemperleyLieb.bend h D).bendAll =
        TemperleyLieb.bend (show 0 + 2 * n = 0 + (n + n) by omega) D := by
      have h₁ := (TemperleyLieb.BendingSanity.bend_comp (show n + n = 0 + (n + n) by omega)
        (show n + n = 0 + (n + n) by omega) (Diagram.id n) (TemperleyLieb.bend h D)).2
      have h₂ : TemperleyLieb.bend (show n + n = 0 + (n + n) by omega) (Diagram.id n) =
          Diagram.rainbowCup n := by
        rw [← TemperleyLieb.BendingSanity.bend_rainbowCup (show 0 + (n + n) = n + n by omega),
          TemperleyLieb.BendingSanity.bend_bend, TemperleyLieb.BendingSanity.bend_refl]
      rw [h₂, Diagram.id_comp, TemperleyLieb.BendingSanity.bend_bend] at h₁
      exact h₁
    rw [Finsupp.domLCongr_single, bendBox_single, e]
    exact key _ D

/-- The two readings of a box as an element of the Temperley–Lieb algebra agree. -/
theorem toTL_eq (Φ : ShadedPlanarIso O (temperleyLieb δ)) {n : ℕ} (x : P (false, n)) :
    Φ.toTL n x = (isBoxModel Φ).toTL n x :=
  ((isBoxModel Φ).toTL_eq (boxEmb_eq_bendBox _ _)).symm

/-- **The product.** Elements are multiplied in the planar algebra as in the Temperley–Lieb algebra.
-/
theorem toTL_mul (Φ : ShadedPlanarIso O (temperleyLieb δ)) {n : ℕ} (x y : P (false, n)) :
    Φ.toTL n (O.mul x y) = Φ.toTL n x * Φ.toTL n y := by
  rw [toTL_eq, toTL_eq, toTL_eq, (isBoxModel Φ).toTL_mul]

/-- The unit, `n` through strands, is the unit of the Temperley–Lieb algebra. -/
theorem toTL_unit (Φ : ShadedPlanarIso O (temperleyLieb δ)) (n : ℕ) :
    Φ.toTL n (O.unit false n) = 1 := by
  rw [toTL_eq, (isBoxModel Φ).toTL_unit]

/-- The diagram with a cap and a cup on the last two strands is the last generator. -/
theorem toTL_capCup (Φ : ShadedPlanarIso O (temperleyLieb δ)) (m : ℕ) (z : ∀ i, P (Empty.elim i)) :
    Φ.toTL (m + 2) (O.act (Picture.capCup false m) z) =
      TL.gen ℂ (δ : ℂ) m (Nat.lt_succ_self (m + 1)) := by
  rw [toTL_eq, (isBoxModel Φ).toTL_capCup]

/-- A through strand added on the right of an element is a strand added on the right in the
Temperley–Lieb algebra. -/
theorem toTL_incl (Φ : ShadedPlanarIso O (temperleyLieb δ)) {n : ℕ} (x : P (false, n)) :
    Φ.toTL (n + 1) (O.incl x) = TL.addStrand ℂ (δ : ℂ) n (Φ.toTL n x) := by
  rw [toTL_eq, toTL_eq, (isBoxModel Φ).toTL_incl]

/-- The dimensions of a Temperley–Lieb planar algebra are the Catalan numbers. -/
theorem finrank_eq_catalan (Φ : ShadedPlanarIso O (temperleyLieb δ)) (n : ℕ) :
    Module.finrank ℂ (P (false, n)) = catalan n :=
  (Φ.toEquiv (false, n)).finrank_eq.trans (TemperleyLiebSanity.finrank_eq_catalan false n)

/-- The first half of the points goes to the top edge: an arc over the first two of six points,
beside two nested arcs, becomes an arc on the top edge, an arc on the bottom edge, and a strand from
the first bottom point to the last top point. -/
theorem toTL_six (Φ : ShadedPlanarIso O (temperleyLieb δ)) {x : P (false, 3)}
    (hx : Φ.toEquiv (false, 3) x =
      Finsupp.single ⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩ 1) :
    Φ.toTL 3 x = (Finsupp.single ⟨Sum.elim ![Sum.inr 2, Sum.inl 2, Sum.inl 1]
      ![Sum.inr 1, Sum.inr 0, Sum.inl 0], by decide⟩ 1 : Diagram 3 3 →₀ ℂ) := by
  change TemperleyLieb.bendHom (δ := (δ : ℂ)) _ (Φ.toEquiv (false, 3) x) = _
  rw [hx]
  refine (TemperleyLieb.BendingSanity.bendHom_single _ _ _).trans ?_
  exact congrArg (Finsupp.single · 1) (Subtype.ext TemperleyLieb.BendingSanity.bend_six_skew)

end Published3.ShadedIsoSanity
