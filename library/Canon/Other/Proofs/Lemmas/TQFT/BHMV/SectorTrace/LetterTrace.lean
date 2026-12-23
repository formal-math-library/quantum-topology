import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceWord
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TraceEquation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceDimension

/-!
# The normalised trace of a knot of a product of letters

Where bands through the base point are given for the factors of a product of classes, with the
values of their pairs the operators of letters on the state space of the next genus, the
normalised trace of a diagram presenting the knot of the product is a power of the root times the
trace of the product of these operators on a slice, over the dimension of the state space.

## Main results

* `Canon.QuantumRep.exists_eq_mul_trace_letterOperator`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction StrandShift BHMVPlanar
open Skein.Torus (planeManifoldOrientation)
open TL (petalMultiplicity)

variable {g : ℕ} (hg : 0 < g) {N : ClosedOrientedManifold 3}
    (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving
      ((StandardCollar.orientation g).prod TQFT.circleOrientation) N.orientation d)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle)}
    {D : LinkDiagram} {S : Finset D.Component}

/-- A word in operators and units agrees with a word in their restrictions on the subspace. -/
theorem coe_letterOperator {V : Type} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    {U₀ : Fin g → Bool → Module.End ℂ V} {D₀ : Fin g → (Module.End ℂ V)ˣ}
    {U : Fin g → Bool → Module.End ℂ W} {Dt : Fin g → (Module.End ℂ W)ˣ}
    (hU : ∀ i pos (v : W), (U i pos v : V) = U₀ i pos v)
    (hDt : ∀ m (v : W), ((Dt m : Module.End ℂ W) v : V) = (D₀ m : Module.End ℂ V) v)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) (v : W) :
    (letterOperator U Dt p v : V) = letterOperator U₀ D₀ p v := by
  have hpow : ∀ m (n : ℤ) (v : W),
      (((Dt m ^ n : (Module.End ℂ W)ˣ) : Module.End ℂ W) v : V) =
        ((D₀ m ^ n : (Module.End ℂ V)ˣ) : Module.End ℂ V) v := by
    intro m n
    induction n using Int.induction_on with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, Module.End.mul_apply, ih, hDt]
      rfl
    | pred n ih =>
      intro v
      rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, Module.End.mul_apply, ih,
        Module.End.mul_apply]
      refine congrArg _ ?_
      have h := hDt m (((Dt m)⁻¹ : (Module.End ℂ W)ˣ).val v)
      rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] at h
      rw [h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  obtain ⟨x, tw⟩ := p
  induction tw generalizing v with
  | nil => exact hU x.1 x.2 v
  | cons kn tw ih =>
    simp only [letterOperator, List.foldr_cons, Module.End.mul_apply] at ih ⊢
    rw [hpow, ih, hpow]

include hd in
/-- **The trace equation of a word of letters**: for bands chosen before the level, with pairs of
the values of the operators of the letters, the normalised trace is a power of the root times the
trace of the word on the slice over the dimension of the state space. -/
theorem exists_eq_mul_trace_letterOperator {j : ℕ} (hj : Even j)
    (cls : (Fin g × Bool) × List (Fin g × ℤ) → FundamentalGroup (Surface g) (base g))
    (ps : List ((Fin g × Bool) × List (Fin g × ℤ)))
    (band : (Fin g × Bool) × List (Fin g × ℤ) → ℝ × ℝ → Surface g)
    (hband : ∀ p ∈ ps, ∃ (he : IsAnnularBand (𝓡 2) (band p)) (h0 : band p (0, 0) = base g),
      IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) (band p) ∧
        BandDipole.loopClass he h0 = cls p)
    (hL : IsGraphKnot (base g) (ps.map cls).prod L)
    (hD : N.IsLinkPresentedBy (L.map d.contMDiff d.injective
      fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective) D S) :
    ∃ k : ℤ, ∀ r : ℕ, j + 2 ≤ r → 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ (U₀ : Fin g → Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))
        (D₀ : Fin g → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ),
        (∀ p ∈ ps, HasPairValue (pointedRepresentation A hg)
          (Skein.twistPolynomial A r ^ (4 * r - 1))
          (Skein.twistPolynomial A r) (band p) (letterOperator U₀ D₀ p)) →
      ∀ (U : Fin g → Bool → Module.End ℂ (petalSlice A g j))
        (Dt : Fin g → (Module.End ℂ (petalSlice A g j))ˣ),
        (∀ i pos (v : petalSlice A g j), (U i pos v : bhmvStateSpace ℂ A [g + 1]) = U₀ i pos v) →
        (∀ m (v : petalSlice A g j),
          ((Dt m : Module.End ℂ (petalSlice A g j)) v : bhmvStateSpace ℂ A [g + 1]) =
            (D₀ m : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])) v) →
      ∀ t : ℂ, D.IsNormalisedTrace S (j + 1) (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
        LinearMap.trace ℂ (petalSlice A g j) (ps.map (letterOperator U Dt)).prod /
          ((∑ a : Fin g → Fin (r - 1),
            petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ) := by
  choose he h0 hpos hcls using hband
  let q : Fin ps.length → (Fin g × Bool) × List (Fin g × ℤ) := fun i => ps[(i.rev : ℕ)]
  let e : Fin ps.length → ℝ × ℝ → Surface g := fun i => band (q i)
  have hmem : ∀ i : Fin ps.length, q i ∈ ps := fun i => List.getElem_mem _
  have key : ∀ {G : Type} [Monoid G] (f : (Fin g × Bool) × List (Fin g × ℤ) → G),
      (List.ofFn fun i : Fin ps.length => f (q i)).reverse.prod = (ps.map f).prod := by
    intro G _ f
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [q]
    simp only [List.length_map] at h₂
    simp only [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.length_ofFn]
    congr 2
    simp only [Fin.val_rev]
    omega
  have : ConnectedSpace N.carrier :=
    d.toHomeomorph.surjective.connectedSpace d.contMDiff.continuous
  obtain ⟨k, hk⟩ := BandDipole.exists_normalisedTrace_eq_trace_slice hg d hd e
    (fun i => he _ (hmem i)) (fun i => hpos _ (hmem i)) (fun i => h0 _ (hmem i)) L
    (show IsGraphKnot (base g) ((List.ofFn fun i : Fin ps.length =>
        BandDipole.loopClass (he _ (hmem i)) (h0 _ (hmem i))).reverse.prod) L by
      rw [show (fun i : Fin ps.length => BandDipole.loopClass (he _ (hmem i)) (h0 _ (hmem i))) =
        fun i => cls (q i) from funext fun i => hcls _ (hmem i), key]
      exact hL) hD
  refine ⟨k * ((j : ℤ) * j + 2 * j), fun r hjr hr A hA U₀ D₀ hval U Dt hU hDt t ht => ?_⟩
  let u : Fin ps.length → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]) :=
    fun i => letterOperator U₀ D₀ (q i)
  have hu : (List.ofFn u).reverse.prod = (ps.map (letterOperator U₀ D₀)).prod := key _
  have hres : ∀ (l : List ((Fin g × Bool) × List (Fin g × ℤ))) (v : petalSlice A g j),
      ((l.map (letterOperator U Dt)).prod v : bhmvStateSpace ℂ A [g + 1]) =
        (l.map (letterOperator U₀ D₀)).prod v := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons p l ih =>
      intro v
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [coe_letterOperator hU hDt, ih]
  have hm : ∀ v ∈ petalSlice A g j, (List.ofFn u).reverse.prod v ∈ petalSlice A g j :=
    fun v hv => by
    rw [hu, ← hres ps ⟨v, hv⟩]
    exact Submodule.coe_mem _
  have htw : (SkeinModule.colourTwist A (j : ℤ) ^ k : ℂˣ) = A ^ (k * ((j : ℤ) * j + 2 * j)) := by
    obtain ⟨m, rfl⟩ := hj
    rw [SkeinModule.colourTwist, zpow_natCast (-1 : ℂˣ), Even.neg_one_pow ⟨m, rfl⟩, one_mul,
      ← zpow_mul, mul_comm]
  rw [hk r j A hr hA hj (by omega) u (fun i => hval _ (hmem i)) hm t ht, htw,
    finrank_bhmvStateSpace_eq_sum_petalMultiplicity hr (IsPrimitiveRoot.coe_units_iff.2 hA)]
  congr 3
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [hres]
  exact LinearMap.congr_fun hu (v : bhmvStateSpace ℂ A [g + 1])

end Canon.QuantumRep

end
