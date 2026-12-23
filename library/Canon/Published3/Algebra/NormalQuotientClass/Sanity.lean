import Canon.Lemmas.Links3.Algebra.NormalQuotientClass
import Canon.Published3.Algebra.NormalQuotient.Sanity
import Canon.Published3.Algebra.NormalQuotientClass
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Tests of the class of a module over a quotient by a normal regular element

* The twisted module exists, and for a central element it is the module itself;
* the class is given by any presentation, and it vanishes exactly if the module lifts;
* for the integers and the element `4` the class of `ℤ / 2` does not vanish.
-/

namespace Published3.IsNormalQuotient

universe u

open CategoryTheory Abelian

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {z : A} (h : IsNormalQuotient π z)
  {X X' : ModuleCat.{u} B}

include h in
/-- Property. Every module has a twisted module. -/
theorem exists_twist (X : ModuleCat.{u} B) : ∃ (X' : ModuleCat.{u} B) (t : X ≃+ X'),
    ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x := by
  have hex (a : A) : ∃ b, a * z = z * b :=
    ((h.mem_ker_iff (a * z)).1 ((RingHom.ker π).mul_mem_left a h.map_eq_zero)).imp fun _ => Eq.symm
  choose f hf using hex
  let τ : A →+* A :=
    { toFun := f
      map_one' := h.regular (by simp only [← hf, one_mul, mul_one])
      map_zero' := h.regular (by simp only [← hf, zero_mul, mul_zero])
      map_add' a b := h.regular (by simp only [← hf, mul_add, add_mul])
      map_mul' a b := h.regular <| by
        simp only [← hf, mul_assoc]
        rw [hf b, ← mul_assoc, hf a, mul_assoc] }
  let σ : B →+* B := π.liftOfSurjective h.surjective ⟨π.comp τ, fun a ha => by
    obtain ⟨b, rfl⟩ := (h.mem_ker_iff a).1 ha
    have h1 : f (z * b) = b * z := h.regular (by simp only [← hf, mul_assoc])
    exact (congrArg π h1).trans (by rw [map_mul, h.map_eq_zero, mul_zero])⟩
  refine ⟨(ModuleCat.restrictScalars σ).obj X, AddEquiv.refl X, fun a b hab x => ?_⟩
  have h1 : σ (π a) = π b := (RingHom.liftOfRightInverse_comp_apply π _ _ _ a).trans
    (congrArg π (h.regular ((hf a).symm.trans hab)))
  exact congrArg (· • x) h1.symm

include h in
/-- Property. For a central element the twisted module is the module itself. -/
theorem refl_twist (hz : ∀ a, Commute z a) (a b : A) (hab : a * z = z * b) (x : X) :
    AddEquiv.refl X (π b • x) = π a • AddEquiv.refl X x := by
  rw [h.regular (hab.symm.trans (hz a).symm)]
  rfl

variable (t : X ≃+ X') (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x)

/-- Property. The class that an `A`-module onto `X` gives does not depend on this module, as long as
only zero is killed by `z` in it. -/
theorem presentationClass_eq_presentationClass {P Q : Type u} [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] {p : P →ₛₗ[π] X} {q : Q →ₛₗ[π] X} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hP : ∀ x : P, z • x = 0 → x = 0)
    (hQ : ∀ x : Q, z • x = 0 → x = 0) :
    h.presentationClass hp t ht hP = h.presentationClass hq t ht hQ :=
  (h.presentationClass_eq hp t ht hP).trans (h.presentationClass_eq hq t ht hQ).symm

/-- Property. The obstruction class of a module `X` vanishes exactly if `X` lifts: there is an
`A`-module `M` with `M / z M = X` in which the elements killed by `z` are those of `z M`. Such an
`M` is a module over `A / z² A`. -/
theorem obstructionClass_eq_zero_iff : h.obstructionClass t ht = 0 ↔
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (q : M →ₛₗ[π] X), Function.Surjective q ∧
      (∀ m, q m = 0 ↔ ∃ n : M, z • n = m) ∧ ∀ m : M, z • m = 0 ↔ ∃ n, z • n = m := by
  refine ⟨fun h0 => ?_, fun ⟨M, _, _, q, hq, hq0, hz⟩ =>
    h.obstructionClass_eq_zero_of_lift t ht hq hq0 hz⟩
  obtain ⟨r, hr⟩ := (h.presentationClass_eq_zero_iff _ t ht _).1 h0
  exact h.exists_lift_of_splitting (fun x =>
    ⟨Finsupp.single x 1, by rw [freeCover_single, map_one, one_smul]⟩) t hr

/-- Value. For the quotient of the integers by `4` the class of `ℤ / 2` does not vanish, nor that of
any other nonzero module killed by `2`. -/
theorem obstructionClass_int_four_ne_zero (h : IsNormalQuotient (Int.castRingHom (ZMod 4)) 4)
    {X : ModuleCat.{0} (ZMod 4)} [Nontrivial X] (hX : ∀ x : X, (2 : ZMod 4) • x = 0)
    {X' : ModuleCat.{0} (ZMod 4)} (t : X ≃+ X') (ht : ∀ a b : ℤ, a * 4 = 4 * b →
      ∀ x, t (Int.castRingHom (ZMod 4) b • x) = Int.castRingHom (ZMod 4) a • t x) :
    h.obstructionClass t ht ≠ 0 := by
  rw [Ne, obstructionClass_eq_zero_iff]
  rintro ⟨M, _, i, q, hq, hq0, hz⟩
  obtain rfl : i = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have h2 (m : M) : ∃ n : M, (4 : ℤ) • n = (2 : ℤ) • m := (hq0 _).1 <| by
    rw [map_smulₛₗ]
    exact hX (q m)
  have h4 (m : M) : (4 : ℤ) • m = 0 := by
    obtain ⟨n, hn⟩ := h2 m
    obtain ⟨n', hn'⟩ := h2 n
    rw [← (hz ((4 : ℤ) • n')).2 ⟨n', rfl⟩, hn', smul_comm, hn, smul_smul]
    rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨m, rfl⟩ := hq x
  exact hx ((hq0 m).2 ((hz m).1 (h4 m)))

end Published3.IsNormalQuotient
