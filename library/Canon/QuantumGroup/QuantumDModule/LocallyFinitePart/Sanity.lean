/-
Tests for the locally finite part of a Hopf algebra.
-/
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart
import Canon.RingTheory.HopfAlgebra.BraidedDual.Sanity

/-!
# Tests for the locally finite part `U'`

The elements with a finite-dimensional adjoint orbit, the coproduct as coaction and the adjoint
action, first in general and then at the elements of a group; central elements, which are
ad-invariant; `U_q(sl_2)`, where `U'` is a proper subalgebra that the antipode does not preserve.
The coaction and the action are the only ones that restrict the coproduct and the adjoint action of
`U`, so that `U'` determines them.
-/

noncomputable section

namespace Hopf.LocallyFinitePartSanity

open TensorProduct Coalgebra

section General

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The underlying space is the ad-locally finite part of the braided dual. -/
theorem toSubmodule_eq : Subalgebra.toSubmodule (locallyFinitePart k U).1 =
    HopfAlgebra.adLocallyFinitePart k U :=
  rfl

/-- An element `x` lies in `U'` exactly when the space `ad(U) x` is finite-dimensional. -/
theorem mem_iff (x : U) : x ∈ (locallyFinitePart k U).1 ↔
    Module.Finite k (LinearMap.range ((Hopf.adjoint k).flip x)) := by
  rw [← show HopfAlgebra.adjointAction (k := k) (H := U) = Hopf.adjoint k from
    LinearMap.ext fun y => LinearMap.ext fun x => HopfAlgebra.adjointAction_eq_hopfAdjoint y x]
  exact HopfAlgebra.AdLocallyFiniteSanity.mem_iff_finite_range x

/-- The coaction is the coproduct `Δ : U' → U ⊗ U'`. -/
theorem lTensor_coact (x : (locallyFinitePart k U).1) :
    (locallyFinitePart k U).1.val.toLinearMap.lTensor U ((locallyFinitePart k U).2.1.coact x) =
      comul (x : U) :=
  FurtherTheory.CoidealSubalgebra.map_coact
    FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite x

/-- `U` acts by `ad(y) x = y₍₁₎ x S(y₍₂₎)`. -/
theorem coe_act (y : U) (x : (locallyFinitePart k U).1) :
    ((locallyFinitePart k U).2.2.act y x : U) = ∑ i ∈ (ℛ k y).index,
      (ℛ k y).left i * x * HopfAlgebra.antipode k ((ℛ k y).right i) :=
  (HopfAlgebra.adjointAction_eq_hopfAdjoint y (x : U)).trans (Hopf.adjoint_eq_sum y (x : U))

/-- A central element `z` is ad-invariant: it lies in `U'`, and `U` acts on it by the counit. -/
theorem central {z : U} (hz : ∀ x : U, x * z = z * x) :
    ∃ h : z ∈ (locallyFinitePart k U).1, ∀ y : U,
      (locallyFinitePart k U).2.2.act y ⟨z, h⟩ = counit (R := k) y • ⟨z, h⟩ :=
  ⟨HopfAlgebra.AdLocallyFiniteSanity.mem_of_central hz, fun y => Subtype.ext
    ((HopfAlgebra.adjointAction_eq_hopfAdjoint y z).trans
      ((Hopf.adjoint_eq_counit_smul_iff_central (R := k) z).2 hz y))⟩

/-- The locally finite part of a finite-dimensional Hopf algebra is everything. -/
theorem eq_top_of_finite [Module.Finite k U] : (locallyFinitePart k U).1 = ⊤ :=
  Subalgebra.toSubmodule_injective HopfAlgebra.AdLocallyFiniteSanity.eq_top_of_finite

end General

section GroupAlgebra

variable {k G : Type*} [Field k] [Group G]

/-- A group element is locally finite exactly when it has finitely many conjugates. -/
theorem of_mem_iff (g : G) : MonoidAlgebra.of k G g ∈ (locallyFinitePart k (MonoidAlgebra k G)).1 ↔
    (Set.range fun c : G => c * g * c⁻¹).Finite :=
  ⟨fun h => by_contra fun hg =>
      HopfAlgebra.AdLocallyFiniteSanity.of_notMem_of_infinite_conjugates g hg h,
    HopfAlgebra.AdLocallyFiniteSanity.of_mem_of_finite_conjugates g⟩

/-- The coaction of a group element is `g ↦ g ⊗ g`. -/
theorem coact_of {g : G} (hg : MonoidAlgebra.of k G g ∈ (locallyFinitePart k _).1) :
    (locallyFinitePart k (MonoidAlgebra k G)).2.1.coact ⟨_, hg⟩ =
      MonoidAlgebra.of k G g ⊗ₜ[k] ⟨_, hg⟩ :=
  FurtherTheory.CoidealSubalgebra.map_val_injective _
    ((lTensor_coact (k := k) ⟨_, hg⟩).trans (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self)

/-- A group acts on its elements by conjugation. -/
theorem act_of {g : G} (hg : MonoidAlgebra.of k G g ∈ (locallyFinitePart k _).1) (h : G) :
    ((locallyFinitePart k (MonoidAlgebra k G)).2.2.act (MonoidAlgebra.of k G h) ⟨_, hg⟩ :
      MonoidAlgebra k G) = MonoidAlgebra.of k G (h * g * h⁻¹) :=
  HopfAlgebra.AdLocallyFiniteSanity.adjointAction_of_of h g

/-- A transposition of the natural numbers has infinitely many conjugates, so `U'` is not everything
there. -/
theorem ne_top_perm : (locallyFinitePart ℚ (MonoidAlgebra ℚ (Equiv.Perm ℕ))).1 ≠ ⊤ := fun h =>
  HopfAlgebra.AdLocallyFiniteSanity.of_swap_notMem
    (show _ ∈ (locallyFinitePart ℚ (MonoidAlgebra ℚ (Equiv.Perm ℕ))).1 from h ▸ Algebra.mem_top)

end GroupAlgebra

open QuantumGroup in
/-- For `q` not a root of unity the locally finite part of `U_q(sl_2)` contains `E`, `F K_α` and
`K_α`, but neither `F` nor `K_α⁻¹ = S(K_α)`. -/
theorem slTwo {k I : Type*} [Field k] [Unique I] (C : CartanDatum I) {q : kˣ}
    (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    let R := RootDatum.rootLattice C
    let U' := (locallyFinitePart k (Uq k q R)).1
    (Uq.E k q R default ∈ U' ∧ Uq.F k q R default * Uq.K k q R (R.root default) ∈ U' ∧
      Uq.K k q R (R.root default) ∈ U') ∧
      Uq.F k q R default ∉ U' ∧ HopfAlgebra.antipode k (Uq.K k q R (R.root default)) ∉ U' :=
  ⟨⟨HopfAlgebra.AdLocallyFiniteSanity.E_mem _, HopfAlgebra.AdLocallyFiniteSanity.F_mul_K_root_mem _,
    HopfAlgebra.AdLocallyFiniteSanity.K_root_mem _⟩,
    HopfAlgebra.AdLocallyFiniteSanity.F_notMem C hq,
    HopfAlgebra.AdLocallyFiniteSanity.antipode_K_root_notMem C hq⟩

end Hopf.LocallyFinitePartSanity

namespace Supplements.QuantumDModule.LocallyFinitePartSanity

open TensorProduct Coalgebra Hopf Hopf.LocallyFinitePartSanity

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The coaction on `U'` is the only one that restricts the coproduct of `U`: no choice enters. -/
theorem eq_coaction {δ : Bialgebra.ComoduleAlgebra k U (locallyFinitePart k U).1}
    (h : ∀ x, (locallyFinitePart k U).1.val.toLinearMap.lTensor U (δ.coact x) = comul (x : U)) :
    δ = (locallyFinitePart k U).2.1 := by
  have e : δ.coact = (locallyFinitePart k U).2.1.coact := AlgHom.ext fun x =>
    FurtherTheory.CoidealSubalgebra.map_val_injective _ ((h x).trans (lTensor_coact x).symm)
  obtain ⟨c, h₁, h₂⟩ := δ
  obtain rfl : c = (locallyFinitePart k U).2.1.coact := e
  rfl

/-- The action of `U` on `U'` is the only one by `x₍₁₎ y S(x₍₂₎)`: no choice enters. -/
theorem eq_action {a : Bialgebra.ModuleAlgebra k U (locallyFinitePart k U).1}
    (h : ∀ (y : U) (x : (locallyFinitePart k U).1), (a.act y x : U) = ∑ i ∈ (ℛ k y).index,
      (ℛ k y).left i * x * HopfAlgebra.antipode k ((ℛ k y).right i)) :
    a = (locallyFinitePart k U).2.2 := by
  have e : a.act = (locallyFinitePart k U).2.2.act := AlgHom.ext fun y => LinearMap.ext fun x =>
    Subtype.ext ((h y x).trans (coe_act y x).symm)
  obtain ⟨c, h₁, h₂⟩ := a
  obtain rfl : c = (locallyFinitePart k U).2.2.act := e
  rfl

end Supplements.QuantumDModule.LocallyFinitePartSanity

end
