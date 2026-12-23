/-
Tests for the presentations of the groups of circle bundles over surfaces with boundary.
-/
import Canon.Published3.Seifert.BundleGroup
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# The group of a circle bundle over a surface with boundary, tested

* The presented group is the semidirect product of the infinite cyclic group of the fibre and the
  free group of the surface.
* So the fibre has infinite order, and a word in the loops of the surface is a power of the fibre
  only if it is empty.
* Over the annulus the group is free abelian of rank two.  Over the Möbius band it is not abelian.
* Elements that do not generate the group do not present it.
-/

namespace Published3.BundleGroupTest

open Published3.Seifert
open FreeGroup (of)

variable {X G : Type*} [Group G]

/-- The action of the free group of the surface on the group of the fibre. -/
def action (ε : X → ℤˣ) : FreeGroup X →* MulAut (Multiplicative ℤ) :=
  (MulAutMultiplicative ℤ).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut ℤˣ ℤ).comp (FreeGroup.lift ε))

/-- A word acts on the fibre by its sign. -/
theorem action_apply (ε : X → ℤˣ) (w : FreeGroup X) (n : ℤ) :
    action ε w (Multiplicative.ofAdd n) = Multiplicative.ofAdd (FreeGroup.lift ε w • n) := rfl

/-- If `a` carries `h` to `h` or to its inverse by conjugation, so does `a⁻¹`. -/
theorem conj_inv {a h : G} {e : ℤˣ} (H : a * h * a⁻¹ = h ^ (e : ℤ)) :
    a⁻¹ * h * a = h ^ (e : ℤ) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [Units.val_one, zpow_one] at H ⊢
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact (mul_inv_eq_iff_eq_mul.1 H).symm
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one] at H ⊢
    rw [← inv_inj, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv, ← H]
    group

/-- In the presented group every word in the loops of the surface acts on the fibre by its sign. -/
theorem conj_word (ε : X → ℤˣ) (w : FreeGroup X) :
    FreeGroup.lift (fun i => (PresentedGroup.of (some i) : PresentedGroup (bundleRelators ε))) w *
        PresentedGroup.of none *
      (FreeGroup.lift (fun i => PresentedGroup.of (some i)) w)⁻¹ =
        PresentedGroup.of none ^ (FreeGroup.lift ε w : ℤ) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    have h := PresentedGroup.one_of_mem (rels := bundleRelators ε) ⟨x, rfl⟩
    rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h
    have h1 := conj_inv (a := (PresentedGroup.of (some x) : PresentedGroup (bundleRelators ε))⁻¹)
      (h := PresentedGroup.of none) (e := ε x) (by rw [inv_inv]; exact h)
    rw [inv_inv] at h1
    simpa using h1
  | inv_of x h =>
    have h1 := conj_inv h
    simpa using h1
  | mul u v hu hv =>
    rw [map_mul, map_mul, Units.val_mul, zpow_mul, ← hu, conj_zpow, ← hv]
    group

/-- The presented group is the semidirect product of the group of the fibre and the free group of
the surface. -/
theorem semidirect (ε : X → ℤˣ) :
    IsBundlePresentation ε (SemidirectProduct.inl (Multiplicative.ofAdd 1) :
      Multiplicative ℤ ⋊[action ε] FreeGroup X) fun i => SemidirectProduct.inr (of i) := by
  have h1 : ∀ w ∈ bundleRelators ε, FreeGroup.lift (fun i : Option X => i.elim
      (SemidirectProduct.inl (Multiplicative.ofAdd 1) : Multiplicative ℤ ⋊[action ε] FreeGroup X)
      fun i => SemidirectProduct.inr (of i)) w = 1 := by
    rintro _ ⟨x, rfl⟩
    have hx : (SemidirectProduct.inr (of x) : Multiplicative ℤ ⋊[action ε] FreeGroup X) *
        SemidirectProduct.inl (Multiplicative.ofAdd 1) * (SemidirectProduct.inr (of x))⁻¹ =
          SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ (ε x : ℤ) := by
      rw [← map_inv, ← SemidirectProduct.inl_aut, action_apply, ← map_zpow, ← ofAdd_zsmul]
      simp [Units.smul_def]
    have := conj_inv hx
    rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one]
    simpa using this
  let f := PresentedGroup.toGroup h1
  let g : Multiplicative ℤ ⋊[action ε] FreeGroup X →* PresentedGroup (bundleRelators ε) :=
    SemidirectProduct.lift (zpowersHom _ (PresentedGroup.of none))
      (FreeGroup.lift fun i => PresentedGroup.of (some i)) fun w => by
        refine MonoidHom.ext_mint ?_
        have := (conj_word ε w).symm
        simpa [action_apply, Units.smul_def] using this
  have f0 : f (PresentedGroup.of none) = SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
    PresentedGroup.toGroup.of h1
  have f1 : ∀ i, f (PresentedGroup.of (some i)) = SemidirectProduct.inr (of i) := fun i =>
    PresentedGroup.toGroup.of h1
  refine ⟨f.toMulEquiv g ?_ ?_, f0, f1⟩
  · refine PresentedGroup.ext fun i => ?_
    rcases i with _ | i
    · simp [f0, g]
    · simp [f1, g]
  · refine SemidirectProduct.hom_ext ?_ ?_
    · refine MonoidHom.ext_mint ?_
      simp [f0, g]
    · refine FreeGroup.ext_hom _ _ fun i => ?_
      simp [f1, g]

/-- A homomorphism carries words to words. -/
theorem map_word {H : Type*} [Group H] (f : G →* H) (x : X → G) (w : FreeGroup X) :
    f (FreeGroup.lift x w) = FreeGroup.lift (fun i => f (x i)) w :=
  DFunLike.congr_fun (f := f.comp (FreeGroup.lift x)) (g := FreeGroup.lift fun i => f (x i))
    (FreeGroup.ext_hom _ _ fun i => by simp) w

/-- The normal form: `h` and the `x i` present the group as that of a circle bundle exactly when
they satisfy the relations and every element is `h ^ n * w` for exactly one integer `n` and one
reduced word `w` in the `x i`. -/
theorem iff_normalForm {ε : X → ℤˣ} {h : G} {x : X → G} :
    IsBundlePresentation ε h x ↔ (∀ i, (x i)⁻¹ * h * x i = h ^ (ε i : ℤ)) ∧
      Function.Bijective fun p : ℤ × FreeGroup X => h ^ p.1 * FreeGroup.lift x p.2 := by
  obtain ⟨e, e0, e1⟩ := semidirect ε
  have hP : Function.Bijective fun p : ℤ × FreeGroup X =>
      (PresentedGroup.of none : PresentedGroup (bundleRelators ε)) ^ p.1 *
        FreeGroup.lift (fun i => PresentedGroup.of (some i)) p.2 := by
    have h1 : ∀ w, e (FreeGroup.lift (fun i => PresentedGroup.of (some i)) w) =
        SemidirectProduct.inr w := fun w => by
      refine (map_word e.toMonoidHom _ w).trans ?_
      refine (congrArg (fun x => FreeGroup.lift x w) (funext e1)).trans ?_
      rw [← map_word, FreeGroup.lift_of_eq_id, MonoidHom.id_apply]
    refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
    have h2 : (e ∘ fun p : ℤ × FreeGroup X => PresentedGroup.of none ^ p.1 *
        FreeGroup.lift (fun i => PresentedGroup.of (some i)) p.2) =
        fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩ := by
      funext p
      rw [Function.comp_apply, map_mul, map_zpow, e0, h1, ← map_zpow, ← ofAdd_zsmul]
      ext <;> simp
    rw [h2]
    exact ⟨fun p q h => Prod.ext (congrArg (fun y => y.left.toAdd) h) (congrArg (·.right) h),
      fun y => ⟨(y.left.toAdd, y.right), rfl⟩⟩
  constructor
  · rintro ⟨f, rfl, hx⟩
    obtain rfl : (fun i => f (PresentedGroup.of (some i))) = x := funext hx
    refine ⟨fun i => ?_, ?_⟩
    · have h := PresentedGroup.one_of_mem (rels := bundleRelators ε) ⟨i, rfl⟩
      rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h
      have h1 := congrArg f h
      rw [map_zpow] at h1
      rw [← map_inv, ← map_mul, ← map_mul]
      exact h1
    · have h2 : (fun p : ℤ × FreeGroup X => f (PresentedGroup.of none) ^ p.1 *
          FreeGroup.lift (fun i => f (PresentedGroup.of (some i))) p.2) =
          f ∘ fun p => PresentedGroup.of none ^ p.1 *
            FreeGroup.lift (fun i => PresentedGroup.of (some i)) p.2 := by
        funext p
        rw [Function.comp_apply, map_mul, map_zpow]
        exact congrArg _ (map_word f.toMonoidHom _ _).symm
      rw [h2]
      exact f.bijective.comp hP
  · rintro ⟨h1, h2⟩
    have h3 : ∀ w ∈ bundleRelators ε, FreeGroup.lift (fun i : Option X => i.elim h x) w = 1 := by
      rintro _ ⟨i, rfl⟩
      rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one]
      simpa using h1 i
    have h4 : (PresentedGroup.toGroup h3 ∘ fun p : ℤ × FreeGroup X =>
        PresentedGroup.of none ^ p.1 * FreeGroup.lift (fun i => PresentedGroup.of (some i)) p.2) =
          fun p => h ^ p.1 * FreeGroup.lift x p.2 := by
      funext p
      rw [Function.comp_apply, map_mul, map_zpow, map_word]
      simp
    exact ⟨MulEquiv.ofBijective (PresentedGroup.toGroup h3)
        ((Function.Bijective.of_comp_iff _ hP).1 (h4 ▸ h2)),
      PresentedGroup.toGroup.of h3, fun i => PresentedGroup.toGroup.of h3⟩

/-- The fibre has infinite order. -/
theorem fibre_infinite {ε : X → ℤˣ} {h : G} {x : X → G} (H : IsBundlePresentation ε h x) {n : ℤ}
    (hn : h ^ n = 1) : n = 0 :=
  congrArg Prod.fst ((iff_normalForm.1 H).2.1 (a₁ := (n, 1)) (a₂ := (0, 1)) (by simp [hn]))

/-- Example.  The circle bundle over the annulus is the product of a torus and an interval, and its
group is free abelian with the fibre and the core of the annulus as a basis. -/
theorem annulus :
    IsBundlePresentation (fun _ : Unit => (1 : ℤˣ)) (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
      fun _ => Multiplicative.ofAdd (0, 1) := by
  refine iff_normalForm.2 ⟨fun _ => by simp, ?_⟩
  have h : ∀ w, FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) w =
      Multiplicative.ofAdd (0, (FreeGroup.mulEquivIntOfUnique w).toAdd) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => rfl
    | of x => simp [FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
    | inv_of x h => rw [map_inv, h, map_inv]; rfl
    | mul u v hu hv => rw [map_mul, hu, hv, map_mul]; rfl
  have e : (fun p : ℤ × FreeGroup Unit => Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ p.1 *
      FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) p.2) =
      fun p => Multiplicative.ofAdd (p.1, (FreeGroup.mulEquivIntOfUnique p.2).toAdd) := by
    funext p
    rw [h, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  rw [e]
  exact ⟨fun p q h => Prod.ext (congrArg (fun y => y.toAdd.1) h)
    (FreeGroup.mulEquivIntOfUnique.injective (congrArg (fun y => y.toAdd.2) h)),
    fun y => ⟨(y.toAdd.1, FreeGroup.mulEquivIntOfUnique.symm (Multiplicative.ofAdd y.toAdd.2)),
      by simp⟩⟩

/-- What fails.  Twice the core does not generate the group. -/
theorem not_twice :
    ¬ IsBundlePresentation (fun _ : Unit => (1 : ℤˣ)) (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
      fun _ => Multiplicative.ofAdd (0, 2) := fun H => by
  obtain ⟨⟨n, w⟩, hp⟩ := (iff_normalForm.1 H).2.2 (Multiplicative.ofAdd (0, 1))
  have h : ∀ w, ∃ m : ℤ,
      FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd ((0 : ℤ), (2 : ℤ))) w =
        Multiplicative.ofAdd (0, 2 * m) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, rfl⟩
    | of x => exact ⟨1, by simp⟩
    | inv_of x h => exact ⟨-1, by simp; rfl⟩
    | mul u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_mul, ha, hb, ← ofAdd_add, mul_add]; rfl⟩
  obtain ⟨m, hm⟩ := h w
  have h2 := congrArg (fun y => y.toAdd.2) hp
  simp only [hm] at h2
  simp at h2
  omega

/-- What fails.  Over the Möbius band the group is not abelian. -/
theorem not_abelian {A : Type*} [CommGroup A] (h x : A) :
    ¬ IsBundlePresentation (fun _ : Unit => (-1 : ℤˣ)) h fun _ => x := fun H => by
  have h1 := (iff_normalForm.1 H).1 ()
  have h2 : h ^ (2 : ℤ) = 1 := by
    rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one] at h1
    nth_rewrite 1 [zpow_two, h1]
    simp
  exact two_ne_zero (fibre_infinite H h2)

end Published3.BundleGroupTest
