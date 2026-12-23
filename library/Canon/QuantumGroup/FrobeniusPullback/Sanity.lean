/-
Tests for the pull-back along the quantum Frobenius homomorphism.
-/
import Canon.QuantumGroup.FrobeniusAdjunction
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples

/-!
# Tests for `QuantumGroup.ReductiveDatum.frobeniusPullback`

* Every `G`: the action is through `Fr`, weight `y` becomes degree `ℓ y`, no other degree occurs
  and the maps stay.
* Every `G`: `Fr^*` is full and faithful, with image the modules on which the small quantum group
  acts by its counit; it is a tensor functor, left adjoint to taking invariants of the small quantum
  group, which undoes it.
* For Lusztig's braiding `Fr^*` is braided and goes to the Müger centre, where the braiding
  exchanges the factors.
* `SL₂`: on the pull-back of the defining module `E` acts by zero and `E^(ℓ)` raises the weight;
  the vector representation of the quantum group is not a pull-back.
* `GL₁` at a cube root of unity: the character of weight `1` gets degree `3`, and a character is
  pulled back exactly when `3` divides its degree.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal

namespace QuantumGroup.FrobeniusPullbackSanity

open ReductiveDatum ReductiveDatum.envelopingAlgebra

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)

/-- `Fr^*` keeps the vector space and lets `u` act as `Fr u`. -/
theorem pullback_action (V : ClassicalRep G ℂ) (u : RestrictedUq G.latticeDatum ℂ q) (v : V.V) :
    ((frobeniusPullback hq).obj V).obj.ρ u v = V.ρ (G.restrictedFrobenius q u) v :=
  rfl

/-- A vector of `Fr^* V` has degree `ℓ y` exactly when it has weight `y`. -/
theorem pullback_weight (V : ClassicalRep G ℂ) (y : Λ) (v : V.V) :
    v ∈ ((frobeniusPullback hq).obj V).obj.weight (orderOf q • y) ↔ v ∈ V.weight y :=
  SetLike.ext_iff.1 (IsQuantumFrobenius.pullbackWeight_nsmul hq V.ρ y) v

/-- The degrees outside `ℓ Λ` do not occur in `Fr^* V`. -/
theorem pullback_weight_eq_zero (V : ClassicalRep G ℂ) {x : Λ} (hx : ∀ y : Λ, orderOf q • y ≠ x)
    (v : V.V) (hv : v ∈ ((frobeniusPullback hq).obj V).obj.weight x) : v = 0 :=
  (Submodule.mem_bot ℂ).1
    ((SetLike.ext_iff.1 (IsQuantumFrobenius.pullbackWeight_eq_bot V.ρ hx) v).1 hv)

/-- `Fr^*` keeps the maps. -/
theorem pullback_map {V V' : ClassicalRep G ℂ} (f : V ⟶ V') (v : V.V) :
    ((frobeniusPullback hq).map f).hom.1 v = f.1 v :=
  rfl

/-- `Fr^*` is full and faithful: two pulled back modules have no more maps over the quantum group
than over `U(𝔤)`. -/
theorem nonempty_fullyFaithful : Nonempty (frobeniusPullback hq).FullyFaithful :=
  haveI := isIso_unit hq
  ⟨(pullbackPushforwardAdjunction hq).fullyFaithfulLOfIsIsoUnit⟩

/-- `Fr_* Fr^*` is the identity: the small quantum group fixes all of a pulled back module. -/
theorem nonempty_comp_pushforward_iso :
    Nonempty (frobeniusPullback hq ⋙ frobeniusPushforward hq ≅ 𝟭 (ClassicalRep G ℂ)) :=
  ⟨pullbackPushforwardIso hq⟩

/-- `Fr^*` is left adjoint to `Fr_*`, the counit being the inclusion of the invariants. -/
theorem exists_adjunction :
    ∃ a : frobeniusPullback hq ⊣ frobeniusPushforward hq,
      ∀ (W : LocallyFiniteLusztigRep G ℂ q) (w : W.obj.smallInvariants),
        (a.counit.app W).hom.1 w = (w : W.obj.V) :=
  ⟨pullbackPushforwardAdjunction hq, fun _ _ => rfl⟩

/-- `Fr^*` is a tensor functor, the comparison maps being the identities of the underlying vector
spaces. -/
theorem exists_monoidal :
    ∃ _ : (frobeniusPullback hq).Monoidal,
      (∀ (V V' : ClassicalRep G ℂ) (v : V.V) (v' : V'.V),
        (μ (frobeniusPullback hq) V V').hom.1 (v ⊗ₜ[ℂ] v') = (v ⊗ₜ[ℂ] v' : V.V ⊗[ℂ] V'.V)) ∧
      ∀ c : ℂ, ((ε (frobeniusPullback hq)).hom.1 c : ℂ) = c :=
  ⟨instMonoidalFrobeniusPullback hq, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-- Weight vectors lift along a surjective morphism of `Rep_q(G)`. -/
theorem exists_mem_weight_of_surjective {X Y : LusztigRep G ℂ q} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) {x : Λ} {w : Y.V} (hw : w ∈ Y.weight x) :
    ∃ u ∈ X.weight x, f.1 u = w :=
  Submodule.mem_map.1 (Submodule.le_of_le_of_iSupIndep (A := fun x => (X.weight x).map f.1)
    (fun x => Submodule.map_le_iff_le_comap.2 (f.2.2 x))
    (by rw [← Submodule.map_iSup, X.iSup_weight, Submodule.map_top, LinearMap.range_eq_top.2 hf])
    Y.iSupIndep_weight x hw)

/-- An object of `Rep_q(G)` is a pull-back exactly when the small quantum group acts on it by its
counit: `E_i` and `F_i` act by zero and the `K_μ` by the identity. -/
theorem essImage_iff (W : LocallyFiniteLusztigRep G ℂ q) :
    (frobeniusPullback hq).essImage W ↔
      (∀ i, W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) = 0) ∧
        (∀ i, W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) = 0) ∧
        ∀ μ, W.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) = 1 := by
  have htop : W.obj.smallInvariants = ⊤ ↔
      (∀ i, W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) = 0) ∧
        (∀ i, W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) = 0) ∧
        ∀ μ, W.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) = 1 := by
    rw [Submodule.eq_top_iff']
    simp only [LusztigRep.mem_smallInvariants, LinearMap.ext_iff]
    exact ⟨fun h => ⟨fun i w => (h w).1 i, fun i w => (h w).2.1 i, fun μ w => (h w).2.2 μ⟩,
      fun h w => ⟨fun i => h.1 i w, fun i => h.2.1 i w, fun μ => h.2.2 μ w⟩⟩
  rw [← htop]
  refine ⟨fun ⟨V, ⟨e⟩⟩ => Submodule.eq_top_iff'.2 fun w => ?_, fun h => ?_⟩
  · have hw : e.hom.hom.1 (e.inv.hom.1 w) = w :=
      LinearMap.congr_fun (congrArg (fun g => g.hom.1) e.inv_hom_id) w
    rw [← hw]
    exact apply_mem_smallInvariants e.hom (mem_smallInvariants_pullback hq V _)
  · have hc := subtype_mem_hom hq W
    refine ⟨frobeniusPushforwardRep hq W, ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv
      (LinearEquiv.ofTop _ h) hc.1 hc.2 fun x w hw => ?_)⟩⟩
    obtain ⟨u, hu, rfl⟩ := exists_mem_weight_of_surjective ⟨_, hc⟩
      (LinearMap.range_eq_top.1 ((Submodule.range_subtype _).trans h)) hw
    exact hu

variable {D : RibbonDatum G ℂ q} (hD : D.qRoot ^ orderOf q = 1)
include hD

/-- For Lusztig's braiding of `Rep_q(G)` the functor `Fr^*` is braided. -/
theorem nonempty_braided :
    letI := FurtherNotions.ModuliAlgebra.braided D
    Nonempty (frobeniusPullback hq).Braided :=
  ⟨frobeniusPullbackBraided hq hD⟩

/-- For Lusztig's braiding of `Rep_q(G)` a pulled back module lies in the Müger centre: its
braidings with any other module exchange the factors, so they are inverse to each other. -/
theorem braiding_comp_braiding (V : ClassicalRep G ℂ) (W : LocallyFiniteLusztigRep G ℂ q) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (∀ (v : V.V) (w : W.obj.V), (β_ ((frobeniusPullback hq).obj V) W).hom.hom.1 (v ⊗ₜ[ℂ] w) =
        (w ⊗ₜ[ℂ] v : W.obj.V ⊗[ℂ] V.V)) ∧
      (β_ ((frobeniusPullback hq).obj V) W).hom ≫ (β_ W ((frobeniusPullback hq).obj V)).hom =
        𝟙 _ := by
  let := FurtherNotions.ModuliAlgebra.braided D
  have h1 := fun (v : V.V) w => braiding_tmul_left hq hD ((frobeniusPullback hq).obj V) W
    (mem_smallInvariants_pullback hq V v) w
  have h2 := fun w (v : V.V) => braiding_tmul_right hq hD W ((frobeniusPullback hq).obj V) w
    (mem_smallInvariants_pullback hq V v)
  refine ⟨h1, ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun v w => ?_))⟩
  exact (congrArg _ (h1 v w)).trans (h2 w v)

end General

/-! ### `SL₂` -/

/-- On the pull-back of the defining module of `SL₂`, `E` acts by zero and `E^(ℓ)` sends the
second basis vector to the first. -/
theorem sl2_pullback_values {p : ℂˣ} (hp : sl2.IsFrobeniusOrder p)
    (v : Fin 2 → ℂ) :
    ((frobeniusPullback hp).obj (ClassicalRep.sl2Std ℂ)).obj.ρ
        (RestrictedUq.E sl2.latticeDatum ℂ p 0 1) v = (0 : Fin 2 → ℂ) ∧
      ((frobeniusPullback hp).obj (ClassicalRep.sl2Std ℂ)).obj.ρ
        (RestrictedUq.E sl2.latticeDatum ℂ p 0 (orderOf p)) (Pi.single (1 : Fin 2) (1 : ℂ)) =
          Pi.single (0 : Fin 2) (1 : ℂ) := by
  refine ⟨?_, ?_⟩
  · change sl2StdRep ℂ (sl2.restrictedFrobenius p _) v = 0
    rw [(isQuantumFrobenius_restrictedFrobenius hp).map_E_one_eq_zero hp,
      map_zero, LinearMap.zero_apply]
  · change sl2StdRep ℂ (sl2.restrictedFrobenius p _) _ = _
    conv_lhs => rw [← one_mul (orderOf p),
      (isQuantumFrobenius_restrictedFrobenius hp).map_E_mul hp,
      envelopingAlgebra.E_one]
    exact sl2StdRep_e_single_one ℂ 0

/-- The Weyl module of highest weight `n` of the quantum group of `SL₂`. -/
def sl2Weyl (p : ℂˣ) (n : ℕ) : LocallyFiniteLusztigRep sl2 ℂ p where
  obj := LusztigRep.weyl sl2 ℂ p (n : ℤ) n rfl
  property _ := ⟨⊤, trivial, inferInstance, fun _ _ _ => trivial, by
    simp only [top_inf_eq]; exact (LusztigRep.iSup_weight _).ge⟩

/-- The vector representation of the quantum group of `SL₂` is not a pull-back, as `E` does not act
on it by zero. -/
theorem sl2_not_essImage {p : ℂˣ} (hp : sl2.IsFrobeniusOrder p) :
    ¬ (frobeniusPullback hp).essImage (sl2Weyl p 1) := fun h => by
  have h1 : sl2.weylRep ℂ p 1 1 rfl (RestrictedUq.E sl2.latticeDatum ℂ p 0 1) = 0 :=
    ((essImage_iff hp _).1 h).1 0
  have h2 := weylRep_E_single sl2 ℂ p 1 1 rfl 0 1 0 1
  rw [h1] at h2
  norm_num at h2

/-! ### `GL₁` -/

open FrobeniusExample

/-- The character of weight `1` pulls back to degree `3`. -/
theorem gl1_pullback_weight :
    ∀ c : (ClassicalRep.torusChar ℂ (1 : ℤ)).V,
      c ∈ ((frobeniusPullback isFrobeniusOrder_zeta).obj
          (ClassicalRep.torusChar ℂ (1 : ℤ))).obj.weight (3 : ℤ) := by
  intro c
  have h := (pullback_weight isFrobeniusOrder_zeta
    (ClassicalRep.torusChar ℂ (1 : ℤ)) 1 c).2 (mem_weightSpace.2 fun μ => torusRep_h ℂ _ μ c)
  have e : orderOf zeta • (1 : ℤ) = 3 := by rw [orderOf_zeta]; norm_num
  exact e ▸ h

/-- For `GL₁` at a cube root of unity the one-dimensional module of degree `x` is a pull-back
exactly when `3` divides `x`. -/
theorem gl1_essImage_line_iff (x : ℤ) :
    (frobeniusPullback isFrobeniusOrder_zeta).essImage (line x) ↔ (3 : ℤ) ∣ x := by
  rw [essImage_iff]
  have hK : ∀ (μ : ℤ →+ ℤ) (c : (line x).obj.V),
      (line x).obj.ρ (RestrictedUq.K (torus ℤ).latticeDatum ℂ zeta μ) c =
        ((zeta ^ μ x : ℂˣ) : ℂ) • c := fun μ c =>
    (line x).obj.K_apply μ x c (line_mem_weight x c)
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => ⟨fun i => i.elim0, fun i => i.elim0, fun μ =>
    LinearMap.ext fun c => ?_⟩⟩
  · have h1 := hK (AddMonoidHom.id ℤ) (1 : ℂ)
    rw [h.2.2] at h1
    have h2 : zeta ^ x = 1 := Units.ext ((mul_one ((zeta ^ x : ℂˣ) : ℂ)).symm.trans h1.symm)
    have h3 := orderOf_dvd_iff_zpow_eq_one.2 h2
    rwa [orderOf_zeta] at h3
  · have h2 : zeta ^ μ x = 1 := by
      rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_zeta, hy, ← smul_eq_mul, map_zsmul, smul_eq_mul]
      exact dvd_mul_right _ _
    rw [hK, h2, Units.val_one, one_smul]
    rfl

end QuantumGroup.FrobeniusPullbackSanity

end
