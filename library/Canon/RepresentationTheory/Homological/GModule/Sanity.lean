import Canon.RepresentationTheory.Homological.GModule
import Mathlib.RepresentationTheory.Coinvariants

open CategoryTheory
open scoped MonoidAlgebra

universe u v w

namespace MonoidAlgebra

variable {k G : Type*} [CommRing k] [Group G]

/-- The augmentation sends `r • g` to `r`: it sums the coefficients.
Catalogue: nt-def-augmentation-ideal. -/
theorem augmentation_single (g : G) (r : k) : augmentation k G (single g r) = r := by
  simp [augmentation]

/-- The augmentation of an element is the sum of its coefficients. -/
theorem augmentation_eq_sum (x : k[G]) : augmentation k G x = x.coeff.sum fun _ r => r := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ha, hb, coeff_add, Finsupp.sum_add_index'] <;> simp
  | single g r => simp [augmentation]

/-- Every group element has augmentation `1`. -/
theorem augmentation_of_eq_one (g : G) : augmentation k G (of k G g) = 1 := by
  simp [augmentation]

/-- The augmentation is onto the ground ring. -/
theorem augmentation_surjective : Function.Surjective (augmentation k G) := fun r =>
  ⟨single 1 r, by simp [augmentation]⟩

/-- The kernel of the augmentation is the augmentation ideal `I_G` of the library, which is
defined as the kernel of the lift of the trivial character. -/
theorem ker_augmentation_eq_augmentationIdeal :
    RingHom.ker (augmentation k G) = augmentationIdeal k G :=
  (augmentationIdeal_eq_ker k G).symm

/-- The zero-sum description of `I_G`: an element lies in the kernel of the augmentation exactly
when its coefficients add up to zero. -/
theorem mem_ker_augmentation_iff (x : k[G]) :
    x ∈ RingHom.ker (augmentation k G) ↔ (x.coeff.sum fun _ r => r) = 0 := by
  rw [RingHom.mem_ker, augmentation_eq_sum]

/-- Each `g - 1` lies in the kernel of the augmentation. -/
theorem of_sub_one_mem_ker_augmentation (g : G) :
    of k G g - 1 ∈ RingHom.ker (augmentation k G) := by
  rw [RingHom.mem_ker, map_sub, augmentation_of_eq_one, map_one, sub_self]

/-- Over a nonzero ring the kernel of the augmentation is a proper ideal: it misses `1`. -/
theorem one_notMem_ker_augmentation [Nontrivial k] :
    (1 : k[G]) ∉ RingHom.ker (augmentation k G) := by
  rw [RingHom.mem_ker, map_one]
  exact one_ne_zero

/-- The powers of the kernel of the augmentation descend: `I_G ^ (n + 1) ≤ I_G ^ n`. -/
theorem ker_augmentation_pow_succ_le (n : ℕ) :
    RingHom.ker (augmentation k G) ^ (n + 1) ≤ RingHom.ker (augmentation k G) ^ n :=
  Ideal.pow_le_pow_right n.le_succ

/-- As a module over the ground ring, the kernel of the augmentation is spanned by the elements
`g - 1`. -/
theorem ker_augmentation_eq_span :
    (RingHom.ker (augmentation k G)).restrictScalars k =
      Submodule.span k (Set.range fun g : G => of k G g - 1) := by
  apply le_antisymm
  · intro x hx
    have hx0 : augmentation k G x = 0 := hx
    have key : ∀ y : k[G], y - single 1 (augmentation k G y) ∈
        Submodule.span k (Set.range fun g : G => of k G g - 1) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        convert add_mem ha hb using 1
        simp only [map_add, single_add]
        abel
      | single g r =>
        have h : single g r - single 1 (augmentation k G (single g r)) = r • (of k G g - 1) := by
          simp [augmentation, smul_sub, one_def]
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    simpa [hx0] using key x
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact of_sub_one_mem_ker_augmentation g

/-- A value in the integral group ring of the group of order two, with generator `s`: the
augmentation of `3 - 5 s` is `-2`. -/
theorem augmentation_three_sub_five_gen :
    augmentation ℤ (Multiplicative (ZMod 2))
      (single 1 3 - single (Multiplicative.ofAdd 1) 5) = -2 := by
  simp [augmentation]

/-- Non-example: in the integral group ring of the group of order two, `g + 1` has augmentation
`2`, so it is not in the kernel. -/
theorem of_add_one_notMem_ker_augmentation (g : Multiplicative (ZMod 2)) :
    of ℤ (Multiplicative (ZMod 2)) g + 1 ∉
      RingHom.ker (augmentation ℤ (Multiplicative (ZMod 2))) := by
  rw [RingHom.mem_ker, map_add, augmentation_of_eq_one, map_one]
  norm_num

/-- Degenerate case: for the trivial group the augmentation is injective, so its kernel is
zero. -/
theorem ker_augmentation_eq_bot_of_subsingleton [Subsingleton G] :
    RingHom.ker (augmentation k G) = ⊥ := by
  have key : ∀ y : k[G], y = single 1 (augmentation k G y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, single_add, ← ha, ← hb]
    | single g r => simp [augmentation, Subsingleton.elim g 1]
  rw [eq_bot_iff]
  intro x hx
  have hx0 : augmentation k G x = 0 := hx
  rw [Submodule.mem_bot, key x, hx0, single_zero]

/-- The augmentation is `G`-invariant for the left regular action: `ε(g x) = ε(x)`. -/
private theorem augmentation_leftRegular (g : G) (x : k[G]) :
    augmentation k G (Representation.leftRegular k G g x) = augmentation k G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single h r => simp

/-- `ℤ[G]_G ≅ ℤ` (here over any commutative ring `k`): the augmentation ideal is exactly
the kernel of `k[G] → k[G]_G`, the span of the `g x - x`; so `ε` identifies the coinvariants of the
left regular module with `k`, the largest quotient of `k[G]` on which `G` acts trivially.
Catalogue: nt-def-augmentation-ideal. -/
theorem mem_augmentationIdeal_iff_mem_coinvariantsKer (x : k[G]) :
    x ∈ augmentationIdeal k G ↔
      x ∈ Representation.Coinvariants.ker (Representation.leftRegular k G) := by
  have key : ∀ y : k[G], y - single 1 (augmentation k G y) ∈
      Representation.Coinvariants.ker (Representation.leftRegular k G) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add, single_add]
      abel
    | single g r =>
      refine Representation.Coinvariants.mem_ker_of_eq g (single 1 r) _ ?_
      simp
  constructor
  · intro hx
    have h0 : augmentation k G x = 0 := RingHom.mem_ker.1 (augmentationIdeal_eq_ker k G ▸ hx)
    simpa [h0] using key x
  · intro hx
    rw [augmentationIdeal_eq_ker, RingHom.mem_ker]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨g, v⟩, rfl⟩ := hy
      rw [map_sub, augmentation_leftRegular, sub_self]
    | zero => simp
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | smul r a _ ha => simp [ha]

/-- Non-instance: the augmentation ideal is proper, `1 ∉ I_G`, over any nonzero ring.
Catalogue: nt-def-augmentation-ideal. -/
theorem one_notMem_augmentationIdeal [Nontrivial k] : (1 : k[G]) ∉ augmentationIdeal k G := by
  intro h
  have h1 : augmentation k G 1 = 0 := RingHom.mem_ker.1 (augmentationIdeal_eq_ker k G ▸ h)
  simp at h1

end MonoidAlgebra

namespace Representation

/-- If `G` acts trivially on `V` then `V_G = V`, i.e. the
quotient map `V → V_G` is bijective.
Catalogue: nt-def-coinvariants. -/
theorem coinvariantsMk_bijective_of_isTrivial {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) [ρ.IsTrivial] :
    Function.Bijective (Coinvariants.mk ρ) := by
  refine ⟨fun x y hxy => ?_, Coinvariants.mk_surjective ρ⟩
  have hker : Coinvariants.ker ρ = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨⟨g, v⟩, rfl⟩
    simp
  rwa [Coinvariants.mk_eq_iff, hker, Submodule.mem_bot, sub_eq_zero] at hxy

end Representation

namespace Rep

section CoindBot

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {M₀ : Type (max v w)}
  [AddCommGroup M₀] [Module k M₀]

/-- The carrier of `Ind^G(M₀)` is all maps `G → M₀`: every map underlies an element.
Catalogue: nt-def-induced-module-from-the-trivial-subgroup. -/
theorem coindBot_surjective :
    Function.Surjective (fun φ : coindBot.{u, v, w} k G M₀ => (φ.1 : G → M₀)) := by
  intro f
  refine ⟨⟨f, fun h x => ?_⟩, rfl⟩
  obtain ⟨h, hh⟩ := h
  rw [Subgroup.mem_bot] at hh
  subst hh
  simp

/-- Milne's action on `Ind^G(M₀)`: `(gφ)(x) = φ(xg)`.
Catalogue: nt-def-induced-module-from-the-trivial-subgroup. -/
theorem coindBot_ρ_apply (g x : G) (φ : coindBot.{u, v, w} k G M₀) :
    ((coindBot.{u, v, w} k G M₀).ρ g φ).1 x = φ.1 (x * g) :=
  rfl

/-- `Ind^G(M₀)` is an induced module.
Catalogue: nt-def-induced-module-from-the-trivial-subgroup. -/
theorem isCoinduced_coindBot : IsCoinduced.{u, v, w} k G (coindBot.{u, v, w} k G M₀) :=
  ⟨M₀, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

end CoindBot

/-- Non-instance: `ℤ` with the trivial action of the group of order two is not induced (an induced
module `Ind^G(M₀)` with trivial action of a nontrivial `G` has `M₀ = 0`, hence is zero).
Catalogue: nt-def-induced-module-from-the-trivial-subgroup. -/
theorem not_isCoinduced_trivial_int :
    ¬ IsCoinduced ℤ (Multiplicative (ZMod 2)) (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) := by
  rintro ⟨M₀, _, _, ⟨e⟩⟩
  have hinv : ∀ (g : Multiplicative (ZMod 2)) (ψ : coindBot ℤ (Multiplicative (ZMod 2)) M₀),
      (coindBot ℤ (Multiplicative (ZMod 2)) M₀).ρ g ψ = ψ := by
    intro g ψ
    have h := Rep.hom_comm_apply e.hom g (e.inv.hom ψ)
    rw [hom_inv_apply] at h
    rw [← h]
    simp
  have hM₀ : ∀ m : M₀, m = 0 := by
    intro m
    obtain ⟨ψ, hψ⟩ := coindBot_surjective (k := ℤ) (G := Multiplicative (ZMod 2))
      (fun x => if x = 1 then m else 0)
    have h : ψ.1 (1 * Multiplicative.ofAdd 1) = ψ.1 1 := by
      rw [← coindBot_ρ_apply (k := ℤ), hinv]
    simp only at hψ
    rw [hψ] at h
    simp at h
    exact (h (by decide)).symm
  have h0 : e.hom.hom (1 : ℤ) = 0 := by
    apply Subtype.ext
    funext x
    exact hM₀ _
  have h1 : e.inv.hom (e.hom.hom (1 : ℤ)) = 1 := by simp
  rw [h0, map_zero] at h1
  exact one_ne_zero h1.symm

/-- The counit `δ : Ind_H^G(N) → N` of `res ⊣ coind` is Milne's evaluation at `1`, `φ ↦ φ(1)`.
Catalogue: nt-con-counit-of-the-induction-restriction-adjunction. -/
theorem resCoindAdjunction_counit_app_apply {G : Type u} [Group G] (H : Subgroup G)
    (N : Rep.{u} ℤ H) (φ : coind H.subtype N) :
    ((resCoindAdjunction ℤ H.subtype).counit.app N).hom φ = φ.1 1 :=
  rfl

end Rep
