/-
Tests for the quantum Frobenius adjunction.
-/
import Canon.QuantumGroup.FrobeniusAdjunction
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusModel
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.FrobeniusWeylExample
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne

/-!
# Tests for `QuantumGroup.ReductiveDatum.frobeniusAdjunction`

* Every `G`: the comparison maps of the two monoidal structures; the braiding exchanges the factors
  on both sides of a pulled back object; the counit is the inclusion of the invariants and every map
  out of a pulled back object lands in them; the composite is identified with the identity functor
  by the identity maps.
* `GL₁` at a cube root of unity `ζ`: all hypotheses hold, and the braiding multiplies by `ζ⁻¹` in
  degree `1`; the comparison map of `Fr_*` for the degrees `1` and `2` is not surjective, so `Fr_*`
  is not strong monoidal.
* `SL₂`: all hypotheses hold at `ζ²`; for a Weyl module the counit is neither zero nor onto.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal

namespace QuantumGroup.FrobeniusAdjunctionSanity

open ReductiveDatum ReductiveDatum.envelopingAlgebra

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)

/-- The vector of `W` that underlies a vector of `Fr_* W`. -/
def incl (W : LocallyFiniteLusztigRep G ℂ q) :
    ((frobeniusPushforward hq).obj W).V →ₗ[ℂ] W.obj.V :=
  W.obj.smallInvariants.subtype

/-- The counit is the inclusion of the invariants. -/
theorem counit_apply (W : LocallyFiniteLusztigRep G ℂ q)
    (u : ((frobeniusPushforward hq).obj W).V) :
    ((pullbackPushforwardAdjunction hq).counit.app W).hom.1 u = incl hq W u :=
  rfl

/-- The image of the counit consists of the vectors that the `E_i` and `F_i` kill and the `K_μ`
fix. -/
theorem exists_counit_eq_iff (W : LocallyFiniteLusztigRep G ℂ q) (w : W.obj.V) :
    (∃ u, ((pullbackPushforwardAdjunction hq).counit.app W).hom.1 u = w) ↔
      (∀ i, W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) w = 0) ∧
      (∀ i, W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) w = 0) ∧
      ∀ μ, W.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) w = w := by
  rw [← LusztigRep.mem_smallInvariants]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩

/-- The unit is an isomorphism. -/
theorem isIso_unit : IsIso (pullbackPushforwardAdjunction hq).unit :=
  ReductiveDatum.isIso_unit hq

/-- The unit sends a vector to itself. -/
theorem unit_apply (V : ClassicalRep G ℂ) (v : V.V) :
    incl hq ((frobeniusPullback hq).obj V)
      (((pullbackPushforwardAdjunction hq).unit.app V).1 v) = v :=
  rfl

/-- A map out of a pulled back object has values in the invariants, and its transpose is the map
itself. -/
theorem transpose_apply (V : ClassicalRep G ℂ) (W : LocallyFiniteLusztigRep G ℂ q)
    (f : (frobeniusPullback hq).obj V ⟶ W) (v : V.V) :
    incl hq W (((pullbackPushforwardAdjunction hq).homEquiv V W f).1 v) = f.hom.1 v := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- All of a pulled back object is invariant. -/
theorem exists_incl_eq (V : ClassicalRep G ℂ) (v : V.V) :
    ∃ u, incl hq ((frobeniusPullback hq).obj V) u = v :=
  ⟨⟨v, mem_smallInvariants_pullback hq V v⟩, rfl⟩

/-- `Fr_* Fr^*` is identified with the identity by the identity map of each vector space. -/
theorem compIso_apply (V : ClassicalRep G ℂ) (v : V.V) :
    incl hq ((frobeniusPullback hq).obj V)
      (((pullbackPushforwardIso hq).inv.app V).1 v) = v :=
  rfl

variable {D : RibbonDatum G ℂ q} (hD : D.qRoot ^ orderOf q = 1)

/-- The comparison maps of `Fr^*` are identities. -/
theorem pullback_μ (V V' : ClassicalRep G ℂ) (v : V.V) (v' : V'.V) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    letI := frobeniusPullbackBraided hq hD
    (μ (frobeniusPullback hq) V V').hom.1 (v ⊗ₜ[ℂ] v') = (v ⊗ₜ[ℂ] v' : V.V ⊗[ℂ] V'.V) :=
  rfl

/-- The unit comparison of `Fr^*` is the identity. -/
theorem pullback_ε (c : ℂ) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    letI := frobeniusPullbackBraided hq hD
    ((ε (frobeniusPullback hq)).hom.1 c : ℂ) = c :=
  rfl

/-- The comparison map of `Fr_*` is the inclusion. -/
theorem pushforward_μ (W W' : LocallyFiniteLusztigRep G ℂ q)
    (u : ((frobeniusPushforward hq).obj W).V) (u' : ((frobeniusPushforward hq).obj W').V) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    letI := frobeniusPushforwardLaxBraided hq hD
    incl hq (W ⊗ W') ((μ (frobeniusPushforward hq) W W').1 (u ⊗ₜ[ℂ] u')) =
      incl hq W u ⊗ₜ[ℂ] incl hq W' u' :=
  frobeniusPushforward_μ_tmul hq W W' u u'

/-- The unit map of `Fr_*` is the inclusion of the trivial module. -/
theorem pushforward_ε (c : ℂ) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    letI := frobeniusPushforwardLaxBraided hq hD
    incl hq (𝟙_ (LocallyFiniteLusztigRep G ℂ q)) ((ε (frobeniusPushforward hq)).1 c) = c :=
  frobeniusPushforward_ε_apply hq c

include hD

/-- The braiding exchanges the factors when the first is pulled back. -/
theorem braiding_pullback_left (V : ClassicalRep G ℂ) (W : LocallyFiniteLusztigRep G ℂ q)
    (v : V.V) (w : W.obj.V) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (β_ ((frobeniusPullback hq).obj V) W).hom.hom.1 (v ⊗ₜ[ℂ] w) =
      (w ⊗ₜ[ℂ] v : W.obj.V ⊗[ℂ] V.V) :=
  braiding_tmul_left hq hD ((frobeniusPullback hq).obj V) W (mem_smallInvariants_pullback hq V v) w

/-- The braiding exchanges the factors when the second is pulled back. -/
theorem braiding_pullback_right (V : ClassicalRep G ℂ) (W : LocallyFiniteLusztigRep G ℂ q)
    (w : W.obj.V) (v : V.V) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (β_ W ((frobeniusPullback hq).obj V)).hom.hom.1 (w ⊗ₜ[ℂ] v) =
      (v ⊗ₜ[ℂ] w : V.V ⊗[ℂ] W.obj.V) :=
  braiding_tmul_right hq hD W ((frobeniusPullback hq).obj V) w (mem_smallInvariants_pullback hq V v)

/-- The pair consists of the braided structure of `Fr^*`, the lax braided structure of `Fr_*`,
the adjunction and the identification of the composite with the identity functor. -/
theorem frobeniusAdjunction_components :
    (G.frobeniusAdjunction hq hD).1 = frobeniusPullbackBraided hq hD ∧
      (G.frobeniusAdjunction hq hD).2.1 = frobeniusPushforwardLaxBraided hq hD ∧
      (G.frobeniusAdjunction hq hD).2.2.1 = pullbackPushforwardAdjunction hq ∧
      (G.frobeniusAdjunction hq hD).2.2.2 = pullbackPushforwardIso hq :=
  ⟨rfl, rfl, rfl, rfl⟩

end General

/-! ### `GL₁` -/

open FrobeniusExample

/-- For `GL₁` at a cube root of unity `ζ` all hypotheses hold, and the functors are braided for a
braiding of `Rep_q(GL₁)` that is not the exchange of the factors: on the object of degree `1` it
multiplies by `ζ⁻¹`. -/
theorem gl1_pair :
    letI := FurtherNotions.ModuliAlgebra.braided datum
    Nonempty ((frobeniusPullback isFrobeniusOrder_zeta).Braided ×
      (frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta).LaxBraided) ∧
      ∀ v w : ℂ, (β_ (line 1) (line 1)).hom.hom.1 (v ⊗ₜ[ℂ] w) =
        ((zeta⁻¹ : ℂˣ) : ℂ) • (w ⊗ₜ[ℂ] v : ℂ ⊗[ℂ] ℂ) := by
  let P := (torus ℤ).frobeniusAdjunction isFrobeniusOrder_zeta datum_qRoot_pow
  refine ⟨⟨P.1, P.2.1⟩, fun v w => ?_⟩
  let A : FreeLusztigRep (torus ℤ) ℂ zeta :=
    ⟨(line 1).obj, inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩
  refine (FurtherNotions.ModuliAlgebra.braiding_map datum (X := line 1) (Y := line 1) (A := A)
    (B := A) (𝟙 _) (𝟙 _) (v ⊗ₜ[ℂ] w)).trans ?_
  rw [ChainFactorization.TorusModel.rMatrix_tmul datum A A (line_mem_weight 1 v)
    (line_mem_weight 1 w), map_smul, map_smul,
    show datum.bicharacter 1 1 = zeta from (congrArg (zeta ^ ·) (mul_one (1 : ℤ))).trans
      (zpow_one zeta)]
  rfl

/-- A coweight pairs the weight `3` into the multiples of `ℓ`. -/
theorem zeta_zpow_three (μ : ℤ →+ ℤ) : ((zeta ^ μ 3 : ℂˣ) : ℂ) = 1 := by
  rw [show (3 : ℤ) = orderOf zeta • (1 : ℤ) by rw [orderOf_zeta]; norm_num, map_nsmul,
    nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one]

/-- The counit for `GL₁` is the inclusion of the invariants. -/
theorem gl1_counit_apply :
    ∀ (W : LocallyFiniteLusztigRep (torus ℤ) ℂ zeta) (u : W.obj.smallInvariants),
      ((pullbackPushforwardAdjunction isFrobeniusOrder_zeta).counit.app W).hom.1 u =
        (u : W.obj.V) :=
  fun _ _ => rfl

/-- For `GL₁` the composite is the identity functor by the identity maps. -/
theorem gl1_compIso_apply :
    ∀ (V : ClassicalRep (torus ℤ) ℂ) (v : V.V),
      (show V.V from ((frobeniusPullback isFrobeniusOrder_zeta).obj V).obj.smallInvariants.subtype
        ((((torus ℤ).frobeniusAdjunction isFrobeniusOrder_zeta
          datum_qRoot_pow).2.2.2.inv.app V).1 v)) = v :=
  fun _ _ => rfl

/-- For `GL₁` the comparison map of `Fr^*` is the identity. -/
theorem gl1_pullback_μ :
    ∀ (V V' : ClassicalRep (torus ℤ) ℂ) (v : V.V) (v' : V'.V),
      letI := FurtherNotions.ModuliAlgebra.braided datum
      letI := frobeniusPullbackBraided isFrobeniusOrder_zeta datum_qRoot_pow
      (μ (frobeniusPullback isFrobeniusOrder_zeta) V V').hom.1 (v ⊗ₜ[ℂ] v') =
          (v ⊗ₜ[ℂ] v' : V.V ⊗[ℂ] V'.V) :=
  fun _ _ _ _ => rfl

/-- For `GL₁` the comparison map of the invariants is the inclusion. -/
theorem gl1_pushforward_μ :
    ∀ (W W' : LocallyFiniteLusztigRep (torus ℤ) ℂ zeta) (u : W.obj.smallInvariants)
      (u' : W'.obj.smallInvariants),
      letI := FurtherNotions.ModuliAlgebra.braided datum
      letI := frobeniusPushforwardLaxBraided isFrobeniusOrder_zeta datum_qRoot_pow
      (W ⊗ W').obj.smallInvariants.subtype
        ((μ (frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta) W W').1 (u ⊗ₜ[ℂ] u')) =
        (u : W.obj.V) ⊗ₜ[ℂ] (u' : W'.obj.V) :=
  fun W W' u u' =>
    frobeniusPushforward_μ_tmul isFrobeniusOrder_zeta W W' u u'

/-- `Fr_*` is not strong monoidal: for the objects of degrees `1` and `2` both invariants vanish
and those of the tensor product do not. -/
theorem gl1_μ_not_surjective :
    letI := FurtherNotions.ModuliAlgebra.braided datum
    letI := frobeniusPushforwardLaxBraided isFrobeniusOrder_zeta datum_qRoot_pow
    ¬ Function.Surjective
      (μ (frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta) (line 1) (line 2)).1 := by
  intro hsurj
  have h1 : ∀ u : (line 1).obj.smallInvariants, u = 0 := fun u =>
    Subtype.ext (eq_zero_of_mem_smallInvariants_line (x := 1) (by norm_num) u.2)
  have hmem : ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) : (line 1).obj.V ⊗[ℂ] (line 2).obj.V) ∈
      (line 1 ⊗ line 2).obj.smallInvariants := by
    refine LusztigRep.mem_smallInvariants _ |>.2 ⟨fun i => i.elim0, fun i => i.elim0, fun μ => ?_⟩
    refine ((line 1 ⊗ line 2).obj.K_apply μ (1 + 2) _
      (Submodule.tmul_mem_tensorGrading (line_mem_weight 1 _) (line_mem_weight 2 _))).trans ?_
    rw [show (1 + 2 : ℤ) = 3 by norm_num, zeta_zpow_three]
    exact one_smul ℂ _
  obtain ⟨t, ht⟩ := hsurj ⟨_, hmem⟩
  have hz : ∀ z : (line 1).obj.smallInvariants ⊗[ℂ] (line 2).obj.smallInvariants, z = 0 :=
    fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [h1 a, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
  rw [show t = 0 from hz t, map_zero] at ht
  have h : (0 : ℂ ⊗[ℂ] ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := congrArg Subtype.val ht
  have h' := congrArg (TensorProduct.lid ℂ ℂ) h
  simp at h'

/-! ### `SL₂` -/

open FrobeniusWeylExample

/-- For the Weyl module of `SL₂` of highest weight `3 ℓ - 2` the counit is neither zero nor onto. -/
theorem sl2_counit {p : ℂˣ} (hp : sl2.IsFrobeniusOrder p) {n : ℕ} (hn : n + 2 = 3 * orderOf p) :
    ((pullbackPushforwardAdjunction hp).counit.app (weyl p n)).hom.1 ≠ 0 ∧
      ¬ Function.Surjective ((pullbackPushforwardAdjunction hp).counit.app (weyl p n)).hom.1 := by
  have hl := hp.one_lt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv := (mem_smallInvariants_weyl_iff hp hn
      (Pi.single ⟨orderOf p - 1, by omega⟩ 1)).2 fun j hj _ =>
        Pi.single_eq_of_ne (fun e => hj (by rw [e, Fin.val_mk]; omega)) _
    exact one_ne_zero (α := ℂ) ((Pi.single_eq_same _ _).symm.trans
      (congrFun (LinearMap.congr_fun h ⟨_, hv⟩) _))
  · obtain ⟨u, hu⟩ := h (Pi.single 0 1)
    exact one_ne_zero (α := ℂ) ((Pi.single_eq_same _ _).symm.trans ((congrFun hu 0).symm.trans
      ((mem_smallInvariants_weyl_iff hp hn u.1).1 u.2 0 (by simp; omega) (by simp; omega))))

/-- The pair of `SL₂` at the square of the cube root of unity `ζ`, for the form `x y / 2` and the
root `ζ`: the counit at the Weyl module of highest weight `7` is neither zero nor onto. -/
theorem sl2_adjunction :
    ∃ (hq : sl2.IsFrobeniusOrder (zeta ^ 2))
      (hD : (LusztigRep.sl2RibbonDatum ℂ zeta).qRoot ^ orderOf (zeta ^ 2) = 1),
      ((sl2.frobeniusAdjunction hq hD).2.2.1.counit.app (weyl (zeta ^ 2) 7)).hom.1 ≠ 0 ∧
        ¬ Function.Surjective
          ((sl2.frobeniusAdjunction hq hD).2.2.1.counit.app (weyl (zeta ^ 2) 7)).hom.1 := by
  have h3 : orderOf (zeta ^ 2) = 3 := by
    rw [Nat.Coprime.orderOf_pow (by rw [orderOf_zeta]; decide), orderOf_zeta]
  have hq : sl2.IsFrobeniusOrder (zeta ^ 2) :=
    ⟨by rw [h3]; norm_num, by rw [h3]; decide, fun i => by
      rw [h3]
      exact Nat.coprime_one_right 3⟩
  exact ⟨hq, h3 ▸ orderOf_zeta ▸ pow_orderOf_eq_one zeta, sl2_counit hq (by rw [h3])⟩

end QuantumGroup.FrobeniusAdjunctionSanity

end
