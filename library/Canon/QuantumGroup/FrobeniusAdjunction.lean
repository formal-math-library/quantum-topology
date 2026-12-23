/-
The adjoint pair of the quantum Frobenius homomorphism.
-/
import Canon.QuantumGroup.ClassicalRepMonoidal
import Canon.QuantumGroup.FrobeniusPullback
import Canon.QuantumGroup.FrobeniusPushforward
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepBraiding
import Canon.Lemmas.QuantumGroup.FrobeniusPullback
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The quantum Frobenius adjunction

Restriction along Lusztig's quantum Frobenius homomorphism and the invariants of the small quantum
group give a braided monoidal functor `Fr^* : Rep(G) → Rep_q(G)` and a lax braided monoidal
functor `Fr_* : Rep_q(G) → Rep(G)`, right adjoint to it, with `Fr_* Fr^*` the identity.  Here
`Rep_q(G)` carries Lusztig's braiding (`FurtherNotions.ModuliAlgebra.braided`), which only exchanges
the factors when the small quantum group fixes one of them.

* `QuantumGroup.ReductiveDatum.frobeniusPullback`,
  `QuantumGroup.ReductiveDatum.frobeniusPushforward`: the two functors, with `QuantumGroup.ReductiveDatum.frobeniusPullbackBraided`,
  `QuantumGroup.ReductiveDatum.frobeniusPushforwardLaxBraided` and
  `QuantumGroup.ReductiveDatum.pullbackPushforwardAdjunction`.
* `QuantumGroup.ReductiveDatum.frobeniusAdjunction`: all of this structure of the pair.
-/

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace ReductiveDatum

section Pullback

variable (hq : G.IsFrobeniusOrder q)

/-- The identity of `ℂ` compares the unit objects in both directions. -/
theorem id_mem_hom_pullback_unit :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∈ LusztigRep.homSubmodule (LusztigRep.trivial G ℂ q)
        (frobeniusPullbackRep hq (ClassicalRep.trivial G ℂ)) ∧
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∈ LusztigRep.homSubmodule
        (frobeniusPullbackRep hq (ClassicalRep.trivial G ℂ)) (LusztigRep.trivial G ℂ q) := by
  have hρ : ∀ a, RestrictedUq.trivialRep G.latticeDatum ℂ q a =
      (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)).comp (G.quantumFrobenius q :
        RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) a := fun a => by
    rw [IsQuantumFrobenius.trivialRep_comp]
  have hw : ∀ x, singleDegree ℂ ℂ (0 : Λ) x ≤
      IsQuantumFrobenius.pullbackWeight q (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)) x := by
    intro x v hv
    by_cases hx : x = 0
    · subst hx
      rw [← smul_zero (orderOf q)]
      refine IsQuantumFrobenius.weightSpace_le_pullbackWeight _ _
        (envelopingAlgebra.mem_weightSpace.2 fun μ => ?_)
      rw [Hopf.trivialRep_apply, envelopingAlgebra.counit_ι, zero_mul, map_zero, Int.cast_zero,
        zero_smul]
    · rw [eq_zero_of_mem_singleDegree ℂ ℂ hx hv]
      exact Submodule.zero_mem _
  exact ⟨⟨fun a => hρ a, fun x _ hv => hw x hv⟩, ⟨fun a => (hρ a).symm, fun x v hv =>
    Submodule.le_of_le_of_iSupIndep hw (iSup_singleDegree ℂ ℂ 0)
      (IsQuantumFrobenius.iSupIndep_pullbackWeight hq _) x hv⟩⟩

/-- The identity of a tensor product compares the two objects on it in both directions. -/
theorem id_mem_hom_pullback_tensor (X Y : ClassicalRep G ℂ) :
    (LinearMap.id : X.V ⊗[ℂ] Y.V →ₗ[ℂ] X.V ⊗[ℂ] Y.V) ∈ LusztigRep.homSubmodule
        (LusztigRep.tensorObj (frobeniusPullbackRep hq X) (frobeniusPullbackRep hq Y))
        (frobeniusPullbackRep hq (ClassicalRep.tensorObj X Y)) ∧
      (LinearMap.id : X.V ⊗[ℂ] Y.V →ₗ[ℂ] X.V ⊗[ℂ] Y.V) ∈ LusztigRep.homSubmodule
        (frobeniusPullbackRep hq (ClassicalRep.tensorObj X Y))
        (LusztigRep.tensorObj (frobeniusPullbackRep hq X) (frobeniusPullbackRep hq Y)) := by
  have hρ : ∀ a, RestrictedUq.tensorRep G.isFiniteType
      (X.ρ.comp (G.quantumFrobenius q :
        RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ))
      (Y.ρ.comp (G.quantumFrobenius q :
        RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) a =
      (Hopf.tensorRep X.ρ Y.ρ).comp (G.quantumFrobenius q :
        RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) a := fun a => by
    rw [IsQuantumFrobenius.tensorRep_comp]
  have hle := IsQuantumFrobenius.tensorGrading_le_pullbackWeight (q := q) X.ρ (σ := Y.ρ)
  exact ⟨⟨fun a => hρ a, fun x _ hv => hle x hv⟩, ⟨fun a => (hρ a).symm, fun x v hv =>
    Submodule.le_of_le_of_iSupIndep hle
      (Submodule.iSup_tensorGrading (IsQuantumFrobenius.iSup_pullbackWeight X.ρ X.iSup_weightSpace)
        (IsQuantumFrobenius.iSup_pullbackWeight Y.ρ Y.iSup_weightSpace))
      (IsQuantumFrobenius.iSupIndep_pullbackWeight hq _) x hv⟩⟩

/-- `Fr^*` is monoidal, by the identities. -/
instance instMonoidalFrobeniusPullback : (frobeniusPullback hq).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _
        ⟨⟨_, (id_mem_hom_pullback_unit hq).1⟩, ⟨_, (id_mem_hom_pullback_unit hq).2⟩,
          rfl, rfl⟩
      μIso := fun X Y => ObjectProperty.isoMk _
        ⟨⟨_, (id_mem_hom_pullback_tensor hq X Y).1⟩,
          ⟨_, (id_mem_hom_pullback_tensor hq X Y).2⟩, rfl, rfl⟩
      μIso_hom_natural_left := fun _ _ =>
        ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      μIso_hom_natural_right := fun _ _ =>
        ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      associativity := fun _ _ _ =>
        ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ =>
        ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ =>
        ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }

end Pullback

section Pushforward

variable (hq : G.IsFrobeniusOrder q)

/-- The inclusion of the invariants is a morphism `Fr^* Fr_* W ⟶ W`. -/
theorem subtype_mem_hom (W : LocallyFiniteLusztigRep G ℂ q) :
    W.obj.smallInvariants.subtype ∈ LusztigRep.homSubmodule
      (frobeniusPullbackRep hq (frobeniusPushforwardRep hq W)) W.obj :=
  ⟨fun a => LinearMap.ext fun w =>
      ((isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).rho_apply_smallInvariants hq
        W.property a w).symm,
    fun x v hv => IsQuantumFrobenius.pullbackWeight_induction _
      (P := (W.obj.weight x).comap W.obj.smallInvariants.subtype) hv fun y hy w hw => by
        rw [Submodule.mem_comap, ← hy]
        exact LusztigRep.mem_weight_of_mem_weightSpace hq W.property hw⟩

/-- All of a pulled back module is invariant under the small quantum group. -/
theorem mem_smallInvariants_pullback (V : ClassicalRep G ℂ)
    (v : V.V) :
    v ∈ ((frobeniusPullback hq).obj V).obj.smallInvariants := by
  have h := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  refine LusztigRep.mem_smallInvariants _ |>.2 ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · change V.ρ (G.quantumFrobenius q (RestrictedUq.E G.latticeDatum ℂ q i 1)) v = 0
    exact LinearMap.congr_fun (show V.ρ _ = 0 by rw [h.map_E_one_eq_zero hq, map_zero]) v
  · change V.ρ (G.quantumFrobenius q (RestrictedUq.F G.latticeDatum ℂ q i 1)) v = 0
    exact LinearMap.congr_fun (show V.ρ _ = 0 by rw [h.map_F_one_eq_zero hq, map_zero]) v
  · exact IsQuantumFrobenius.pullback_K_apply V.ρ (G.quantumFrobenius q) μ v

/-- The identity of `V` is a map of modules into the invariants of `Fr^* V`. -/
theorem isRepHom_toInvariants (V : ClassicalRep G ℂ) :
    Hopf.IsRepHom V.ρ
      (LusztigRep.invariantsAction hq ((frobeniusPullback hq).obj V).property)
      ((LinearMap.id : V.V →ₗ[ℂ] V.V).codRestrict
        ((frobeniusPullback hq).obj V).obj.smallInvariants
        (mem_smallInvariants_pullback hq V)) :=
  envelopingAlgebra.isRepHom_of_generators (ρ := V.ρ)
      (σ := LusztigRep.invariantsAction hq ((frobeniusPullback hq).obj V).property)
      ((LinearMap.id : V.V →ₗ[ℂ] V.V).codRestrict
        ((frobeniusPullback hq).obj V).obj.smallInvariants
        (mem_smallInvariants_pullback hq V))
      (fun μ => LinearMap.congr_fun
        (f := (LinearMap.id : V.V →ₗ[ℂ] V.V).codRestrict
            ((frobeniusPullback hq).obj V).obj.smallInvariants
            (mem_smallInvariants_pullback hq V) ∘ₗ
          V.ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)))
        (g := LusztigRep.invariantsAction hq ((frobeniusPullback hq).obj V).property
            (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) ∘ₗ
          (LinearMap.id : V.V →ₗ[ℂ] V.V).codRestrict
            ((frobeniusPullback hq).obj V).obj.smallInvariants
            (mem_smallInvariants_pullback hq V))
        (LinearMap.ext_on_range (v := fun p : Σ y, V.weight y => (p.2 : V.V))
          (by rw [← top_le_iff, ← V.iSup_weightSpace]
              exact iSup_le fun y w hw => Submodule.subset_span ⟨⟨y, w, hw⟩, rfl⟩)
          fun ⟨y, w, hw⟩ => Subtype.ext (by
            change V.ρ _ w = _
            rw [LinearMap.comp_apply, LusztigRep.invariantsAction_h,
              envelopingAlgebra.mem_weightSpace.1 hw]
            refine Eq.trans ?_ (LusztigRep.invH_apply_of_mem ((frobeniusPullback hq).obj V).obj μ
              ⟨w, mem_smallInvariants_pullback hq V w⟩
              (IsQuantumFrobenius.weightSpace_le_pullbackWeight V.ρ y hw)).symm
            rw [map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _
                (Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)))]
            rfl)))
      (fun i v => Subtype.ext (by
        rw [LusztigRep.invariantsAction_e]
        change V.ρ _ v =
          V.ρ (G.quantumFrobenius q (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q))) v
        conv_rhs => rw [← one_mul (orderOf q),
          (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).map_E_mul hq,
          envelopingAlgebra.E_one]))
      (fun i v => Subtype.ext (by
        rw [LusztigRep.invariantsAction_f]
        change V.ρ _ v =
          V.ρ (G.quantumFrobenius q (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q))) v
        conv_rhs => rw [← one_mul (orderOf q),
          (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).map_F_mul hq,
          envelopingAlgebra.F_one]))

/-- The adjunction `Fr^* ⊣ Fr_*`: the unit is the identity of each object of `Rep(G)`, seen in
the invariants of its pull-back, and the counit is the inclusion of the invariants.

See more: ganev-jordan-safronov p.7
Convention: the adjunction of the passage, given by these unit and counit; it needs no braiding. -/
def pullbackPushforwardAdjunction : frobeniusPullback hq ⊣ frobeniusPushforward hq :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun V => ⟨_, isRepHom_toInvariants hq V⟩
          naturality := fun _ _ _ => ClassicalRep.hom_ext (LinearMap.ext fun _ => rfl) }
      counit :=
        { app := fun W => ObjectProperty.homMk ⟨_, subtype_mem_hom hq W⟩
          naturality := fun _ _ _ =>
            ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun _ => rfl)) }
      left_triangle := by
        ext V
        exact LusztigRep.hom_ext (LinearMap.ext fun (_ : V.V) => rfl)
      right_triangle := by
        ext W
        exact ClassicalRep.hom_ext (LinearMap.ext fun _ => rfl) }

/-- The unit is invertible, the invariants of a pull-back being the whole module. -/
theorem isIso_unit : IsIso (pullbackPushforwardAdjunction hq).unit :=
  haveI : ∀ V, IsIso ((pullbackPushforwardAdjunction hq).unit.app V) := fun V =>
    (ClassicalRep.isoOfLinearEquiv (X := V)
      (Y := (frobeniusPushforward hq).obj ((frobeniusPullback hq).obj V))
      { (LinearMap.id : V.V →ₗ[ℂ] V.V).codRestrict
          ((frobeniusPullback hq).obj V).obj.smallInvariants
          (mem_smallInvariants_pullback hq V) with
        invFun := fun w => w.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (isRepHom_toInvariants hq V)).isIso_hom
  NatIso.isIso_of_isIso_app _

/-- The invariants of a pull-back are the module itself: `Fr_* Fr^*` is the identity functor, by
the inverse of the unit. -/
def pullbackPushforwardIso :
    frobeniusPullback hq ⋙ frobeniusPushforward hq ≅ 𝟭 (ClassicalRep G ℂ) :=
  haveI := isIso_unit hq
  (asIso (pullbackPushforwardAdjunction hq).unit).symm

end Pushforward

variable (hq : G.IsFrobeniusOrder q)
include hq

/-- The comparison map of `Fr_*` is the inclusion of `X^u ⊗ Y^u` in `(X ⊗ Y)^u`. -/
theorem frobeniusPushforward_μ_tmul (X Y : LocallyFiniteLusztigRep G ℂ q)
    (v : X.obj.smallInvariants) (w : Y.obj.smallInvariants) :
    letI := (pullbackPushforwardAdjunction hq).rightAdjointLaxMonoidal
    (X ⊗ Y).obj.smallInvariants.subtype ((μ (frobeniusPushforward hq) X Y).1 (v ⊗ₜ[ℂ] w)) =
      (v : X.obj.V) ⊗ₜ[ℂ] (w : Y.obj.V) :=
  rfl

/-- The unit map of `Fr_*` is the inclusion of the trivial module. -/
theorem frobeniusPushforward_ε_apply (c : ℂ) :
    letI := (pullbackPushforwardAdjunction hq).rightAdjointLaxMonoidal
    (𝟙_ (LocallyFiniteLusztigRep G ℂ q)).obj.smallInvariants.subtype
      ((ε (frobeniusPushforward (G := G) hq)).1 c) = c :=
  rfl

/-- A vector that the small quantum group fixes comes from an object of finite dimension that it
fixes. -/
theorem exists_free_hom_of_mem_smallInvariants (X : LocallyFiniteLusztigRep G ℂ q) {v : X.obj.V}
    (hv : v ∈ X.obj.smallInvariants) :
    ∃ (A : FreeLusztigRep G ℂ q) (f : A.obj ⟶ X.obj) (a : A.obj.V),
      A.obj.smallInvariants = ⊤ ∧ f.1 a = v := by
  obtain ⟨A, g, hg, h⟩ := FurtherNotions.ModuliAlgebra.exists_free_hom
    ((frobeniusPullback hq).obj ((frobeniusPushforward hq).obj X)) {⟨v, hv⟩}
  obtain ⟨a, ha⟩ := h _ (Finset.mem_singleton_self _)
  refine ⟨A, g ≫ ⟨_, subtype_mem_hom hq X⟩, a, Submodule.eq_top_iff'.2 fun b c hc => hg ?_,
    congrArg Subtype.val ha⟩
  refine (LinearMap.congr_fun (g.2.1 c) b).trans ?_
  rw [LinearMap.comp_apply, map_smul]
  exact mem_smallInvariants_pullback hq _ (g.1 b) c hc

variable {D : RibbonDatum G ℂ q} (hD : D.qRoot ^ orderOf q = 1)
include hD

/-- Lusztig's braiding exchanges the factors when the small quantum group fixes the first one. -/
theorem braiding_tmul_left (X Y : LocallyFiniteLusztigRep G ℂ q) {v : X.obj.V}
    (hv : v ∈ X.obj.smallInvariants) (w : Y.obj.V) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (β_ X Y).hom.hom.1 (v ⊗ₜ[ℂ] w) = w ⊗ₜ[ℂ] v := by
  obtain ⟨A, f, a, hA, rfl⟩ := exists_free_hom_of_mem_smallInvariants hq X hv
  obtain ⟨B, g, -, h⟩ := FurtherNotions.ModuliAlgebra.exists_free_hom Y {w}
  obtain ⟨b, rfl⟩ := h _ (Finset.mem_singleton_self _)
  refine (FurtherNotions.ModuliAlgebra.braiding_map D f g (a ⊗ₜ[ℂ] b)).trans ?_
  rw [ChainFactorization.rMatrix_eq_one_left hq (RibbonDatum.bicharacter_nsmul_left hD) hA]
  rfl

/-- Lusztig's braiding exchanges the factors when the small quantum group fixes the second one. -/
theorem braiding_tmul_right (X Y : LocallyFiniteLusztigRep G ℂ q) (v : X.obj.V) {w : Y.obj.V}
    (hw : w ∈ Y.obj.smallInvariants) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (β_ X Y).hom.hom.1 (v ⊗ₜ[ℂ] w) = w ⊗ₜ[ℂ] v := by
  obtain ⟨B, g, b, hB, rfl⟩ := exists_free_hom_of_mem_smallInvariants hq Y hw
  obtain ⟨A, f, -, h⟩ := FurtherNotions.ModuliAlgebra.exists_free_hom X {v}
  obtain ⟨a, rfl⟩ := h _ (Finset.mem_singleton_self _)
  refine (FurtherNotions.ModuliAlgebra.braiding_map D f g (a ⊗ₜ[ℂ] b)).trans ?_
  rw [ChainFactorization.rMatrix_eq_one_right hq (RibbonDatum.bicharacter_nsmul_left hD) hB]
  rfl

/-- `Fr^*` is a braided monoidal functor for Lusztig's braiding of `Rep_q(G)`, the comparison maps
being the identities: on pulled back modules the braiding exchanges the factors.

See more: ganev-jordan-safronov p.7
See more: ganev-jordan-safronov p.18
Convention: that `Fr^*` is a braided tensor functor; the braiding of `Rep_q(G)` is that of the second passage, for any form `B` and root `q^(1/d)` of `ℓ`-th power `1`. -/
@[instance_reducible]
def frobeniusPullbackBraided :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (frobeniusPullback hq).Braided :=
  letI := FurtherNotions.ModuliAlgebra.braided D
  { instMonoidalFrobeniusPullback hq with
    braided := fun X Y => ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (TensorProduct.ext' fun (v : X.V) (w : Y.V) =>
        (braiding_tmul_left hq hD ((frobeniusPullback hq).obj X) ((frobeniusPullback hq).obj Y)
          (mem_smallInvariants_pullback hq X v) w).symm)) }

/-- `Fr_*` is a lax braided monoidal functor for Lusztig's braiding of `Rep_q(G)`, by the
inclusions of `X^u ⊗ Y^u` in `(X ⊗ Y)^u` and of the trivial module in its invariants.

See more: ganev-jordan-safronov p.7
See more: ganev-jordan-safronov p.18
Convention: the monoidal structure of `Fr_*` in the first passage, which is lax and not strong (invariants of a tensor product can exceed the product of the invariants); it is the structure adjoint to that of `Fr^*`; the braiding of `Rep_q(G)` is that of the second passage, for any form `B` and root `q^(1/d)` of `ℓ`-th power `1`. -/
@[instance_reducible]
def frobeniusPushforwardLaxBraided :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (frobeniusPushforward (G := G) hq).LaxBraided :=
  letI := FurtherNotions.ModuliAlgebra.braided D
  { (pullbackPushforwardAdjunction hq).rightAdjointLaxMonoidal with
    braided := fun X Y => ClassicalRep.hom_ext (TensorProduct.ext'
      fun (v : X.obj.smallInvariants) (w : Y.obj.smallInvariants) => Subtype.ext
        (braiding_tmul_left hq hD X Y v.2 w)) }

end ReductiveDatum

/-- The **quantum Frobenius adjunction** `(Fr^*, Fr_*)` of a connected reductive group `G` at a
root of unity `q` whose order `ℓ > 1` is odd and prime to the symmetrizers `d_i`.

* `Fr^* : Rep(G) → Rep_q(G)` is restriction along Lusztig's homomorphism
  `Fr : U_q^L → U(𝔤)`: the vector space and the maps stay the same, `u` acts as `Fr u`, and a
  vector of weight `y` gets degree `ℓ y`.  It is braided monoidal, with identities as
  comparison maps.
* `Fr_* : Rep_q(G) → Rep(G)` sends a module to its vectors on which the small quantum group
  acts through the counit: `e_i`, `f_i` act on them as `E_i^(ℓ)`, `F_i^(ℓ)` and a vector of
  degree `ℓ y` gets weight `y`.  It is lax braided monoidal, by the inclusions
  `X^u ⊗ Y^u → (X ⊗ Y)^u` and that of the trivial module.
* `Fr^*` is left adjoint to `Fr_*`, with counit the inclusion of the invariants, and
  `Fr_* Fr^*` is the identity functor.

The braiding of `Rep_q(G)` is Lusztig's: in objects of finite dimension it sends `v ⊗ w`, for
vectors `v`, `w` of degrees `x`, `y`, to `q^(-B (x, y)) Θ (v ⊗ w)` with the factors exchanged, where
`Θ` is the quasi-R-matrix.  It depends on the form `B` on the weights, with values in `(1/d)ℤ`, and
on the root `q^(1/d)` of `q`, whose `ℓ`-th power is `1`.

As the invariants of a pull-back are the whole space, the composite is identified with the
identity by the identity map.

See more: ganev-jordan-safronov p.7
See more: ganev-jordan-safronov p.7
See more: ganev-jordan-safronov p.18
Convention: `Rep(G)`, `Rep_q(G)`: `ClassicalRep` over `ℂ`, weight-graded `LocallyFiniteLusztigRep`; laws of `Fr` proved; braiding: that of the third passage, for any form `B` and root `q^(1/d)` of `ℓ`-th power `1`; `Fr_*` lax, not strong; composite is id. -/
def ReductiveDatum.frobeniusAdjunction (hq : G.IsFrobeniusOrder q) {D : RibbonDatum G ℂ q}
    (hD : D.qRoot ^ orderOf q = 1) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    (ReductiveDatum.frobeniusPullback hq).Braided ×
      (ReductiveDatum.frobeniusPushforward (G := G) hq).LaxBraided ×
      (ReductiveDatum.frobeniusPullback hq ⊣ ReductiveDatum.frobeniusPushforward hq) ×
      (ReductiveDatum.frobeniusPullback hq ⋙ ReductiveDatum.frobeniusPushforward hq ≅
        𝟭 (ClassicalRep G ℂ)) :=
  (ReductiveDatum.frobeniusPullbackBraided hq hD,
    ReductiveDatum.frobeniusPushforwardLaxBraided hq hD,
    ReductiveDatum.pullbackPushforwardAdjunction hq,
    ReductiveDatum.pullbackPushforwardIso hq)

end QuantumGroup

end
