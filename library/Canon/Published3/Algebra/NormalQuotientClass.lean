import Canon.Lemmas.Links3.Algebra.ExtendScalarsQuotient
import Canon.Published3.Algebra.NormalQuotient
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The class of a module over a quotient by a left regular normal element

Let `B = A / z A` for a normal element `z` of `A` that is left regular, for example an element of a
commutative ring that is not a zero divisor. A `B`-module `X` has a class of degree two over `B`,
the obstruction to lifting it to `A / z² A`. The multiplication by such classes is the cohomology
operator of Eisenbud and Gulliksen.

## Main definitions

* `Published3.IsNormalQuotient.obstructionClass`: the class.
-/

noncomputable section

universe u

open CategoryTheory Abelian

namespace Published3

variable {A B : Type u} [Ring A] [Ring B]

namespace IsNormalQuotient

variable {π : A →+* B} {z : A} (h : IsNormalQuotient π z) {X X' : ModuleCat.{u} B}
  {P : Type u} [AddCommGroup P] [Module A P] (p : P →ₛₗ[π] X)

/-- The map `B ⊗ P → X` given by a map `P → X`. -/
def base : ExtendScalars π P →ₗ[B] X :=
  ExtendScalars.lift π p.toAddMonoidHom p.map_smulₛₗ

/-- The value at `1 ⊗ x`. -/
theorem base_mk (x : P) : base p (ExtendScalars.mk π x) = p x :=
  ExtendScalars.lift_mk π p.toAddMonoidHom _ x

/-- The composition `B ⊗ K → B ⊗ P → X` is zero. -/
theorem base_map_subtype (x : ExtendScalars π (LinearMap.ker p)) :
    base p (ExtendScalars.map π (LinearMap.ker p).subtype x) = 0 := by
  have h0 : base p ∘ₗ ExtendScalars.map π (LinearMap.ker p).subtype = 0 :=
    ExtendScalars.hom_ext π fun k => (base_mk p k.1).trans k.2
  exact LinearMap.congr_fun h0 x

/-- The map `B ⊗ K → L` from the kernel `K` of `P → X` to the kernel `L` of `B ⊗ P → X`. -/
def toBaseKer : ExtendScalars π (LinearMap.ker p) →ₗ[B] LinearMap.ker (base p) :=
  (ExtendScalars.map π (LinearMap.ker p).subtype).codRestrict _ (base_map_subtype p)

variable {p}

/-- The sequence `0 → L → B ⊗ P → X → 0` is exact. -/
theorem shortExact_base (hp : Function.Surjective p) : (base p).shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer fun x =>
    ⟨ExtendScalars.mk π (Function.surjInv hp x), (base_mk p _).trans (Function.surjInv_eq hp x)⟩

include h

/-- The element `z` goes to zero. -/
theorem map_eq_zero : π z = 0 :=
  (h.mem_ker_iff z).2 ⟨1, mul_one z⟩

/-- The multiples by `z` lie in the kernel. -/
theorem smul_mem_ker (x : P) : z • x ∈ LinearMap.ker p := by
  rw [LinearMap.mem_ker, map_smulₛₗ, h.map_eq_zero, zero_smul]

/-- The element `1 ⊗ z x` of `B ⊗ K`. -/
def mulClass (p : P →ₛₗ[π] X) (x : P) : ExtendScalars π (LinearMap.ker p) :=
  ExtendScalars.mk π ⟨z • x, h.smul_mem_ker x⟩

/-- The element `1 ⊗ z x` is additive in `x`. -/
theorem mulClass_add (x y : P) : h.mulClass p (x + y) = h.mulClass p x + h.mulClass p y :=
  (congrArg _ (Subtype.ext (smul_add z x y))).trans (map_add _ _ _)

/-- The element `1 ⊗ z b x` is a multiple of `1 ⊗ z x`. -/
theorem mulClass_smul {a b : A} (hab : a * z = z * b) (x : P) :
    h.mulClass p (b • x) = π a • h.mulClass p x := by
  refine (congrArg _ (Subtype.ext ?_)).trans (ExtendScalars.mk_smul π a _)
  change z • b • x = a • z • x
  rw [smul_smul, smul_smul, hab]

/-- The element `1 ⊗ z x` depends only on the image of `x` in `X`. -/
theorem mulClass_eq {x y : P} (hxy : p x = p y) : h.mulClass p x = h.mulClass p y := by
  have hk : x - y ∈ LinearMap.ker p := by rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
  have h0 : h.mulClass p (x - y) = 0 := by
    refine (ExtendScalars.mk_smul π z (⟨x - y, hk⟩ : LinearMap.ker p)).trans ?_
    rw [h.map_eq_zero, zero_smul]
  rw [← sub_add_cancel x y, h.mulClass_add, h0, zero_add]

variable (hp : Function.Surjective p) (t : X ≃+ X')
  (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x)

/-- The map `X' → B ⊗ K` that sends `t (p x)` to `1 ⊗ z x`. -/
def fromTwist : X' →ₗ[B] ExtendScalars π (LinearMap.ker p) where
  toFun x := h.mulClass p (Function.surjInv hp (t.symm x))
  map_add' x y := by
    rw [← h.mulClass_add]
    refine h.mulClass_eq ?_
    rw [LinearMap.map_add, Function.surjInv_eq hp, Function.surjInv_eq hp, Function.surjInv_eq hp,
      map_add]
  map_smul' b x := by
    obtain ⟨a, rfl⟩ := h.surjective b
    obtain ⟨b, hb⟩ := (h.mem_ker_iff (a * z)).1 ((RingHom.ker π).mul_mem_left a h.map_eq_zero)
    rw [RingHom.id_apply, ← h.mulClass_smul hb.symm]
    refine h.mulClass_eq ?_
    rw [LinearMap.map_smulₛₗ, Function.surjInv_eq hp, Function.surjInv_eq hp, t.symm_apply_eq,
      ht a b hb.symm, t.apply_symm_apply]

/-- The composition `X' → B ⊗ K → L` is zero. -/
theorem toBaseKer_mulClass (x : P) : toBaseKer p (h.mulClass p x) = 0 := by
  refine Subtype.ext ((ExtendScalars.mk_smul π z x).trans ?_)
  rw [h.map_eq_zero, zero_smul]
  rfl

/-- The sequence `0 → X' → B ⊗ K → L → 0`. -/
def kerSequence : ShortComplex (ModuleCat.{u} B) :=
  ShortComplex.mk (X₂ := ModuleCat.of B (ExtendScalars π (LinearMap.ker p)))
    (X₃ := ModuleCat.of B (LinearMap.ker (base p)))
    (ModuleCat.ofHom (h.fromTwist hp t ht)) (ModuleCat.ofHom (toBaseKer p))
    (ModuleCat.hom_ext (LinearMap.ext fun _ => h.toBaseKer_mulClass _))

/-- An element `1 ⊗ m` of the extension of scalars is zero exactly if `m` is a multiple of `z`. -/
theorem mk_eq_zero_iff {M : Type u} [AddCommGroup M] [Module A M] {m : M} :
    ExtendScalars.mk π m = 0 ↔ ∃ n, z • n = m := by
  rw [ExtendScalars.mk_eq_zero_iff h.surjective]
  constructor
  · intro hm
    induction hm using Submodule.smul_induction_on' with
    | smul a ha m _ =>
      obtain ⟨b, rfl⟩ := (h.mem_ker_iff a).1 ha
      exact ⟨b • m, (mul_smul z b m).symm⟩
    | add x _ y _ hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨n, rfl⟩ := hy
      exact ⟨m + n, smul_add z m n⟩
  · rintro ⟨n, rfl⟩
    exact Submodule.smul_mem_smul h.map_eq_zero trivial

/-- The sequence is exact if no element of `P` except zero is killed by `z`. -/
theorem shortExact_kerSequence (hP : ∀ x : P, z • x = 0 → x = 0) :
    (h.kerSequence hp t ht).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ?_
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := ExtendScalars.mk_surjective h.surjective y
      obtain ⟨x, hx⟩ := h.mk_eq_zero_iff.1 (congrArg Subtype.val hy : ExtendScalars.mk π k.1 = 0)
      refine ⟨t (p x), ?_⟩
      have hk : h.mulClass p x = ExtendScalars.mk π k := congrArg _ (Subtype.ext hx)
      refine (h.mulClass_eq ?_).trans hk
      rw [Function.surjInv_eq hp, t.symm_apply_apply]
    · rintro ⟨x, rfl⟩
      exact h.toBaseKer_mulClass _
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    obtain ⟨k, hk⟩ := h.mk_eq_zero_iff.1 hx
    have hk1 : Function.surjInv hp (t.symm x) - k.1 = 0 := hP _ <| by
      rw [smul_sub, sub_eq_zero]
      exact (congrArg Subtype.val hk).symm
    have hx0 : t.symm x = 0 := by
      rw [← Function.surjInv_eq hp (t.symm x), sub_eq_zero.1 hk1]
      exact k.2
    exact t.symm.injective (hx0.trans (map_zero _).symm)
  · refine (ModuleCat.epi_iff_surjective _).2 fun l => ?_
    obtain ⟨x, hx⟩ := ExtendScalars.mk_surjective h.surjective l.1
    exact ⟨ExtendScalars.mk π ⟨x, by rw [LinearMap.mem_ker, ← base_mk, hx, l.2]⟩, Subtype.ext hx⟩

/-- The class given by a map `p` onto `X` from an `A`-module `P` in which only zero is killed by
`z`: that of the exact sequence `0 → X' → B ⊗ K → B ⊗ P → X → 0`, where `K` is the kernel of `p`. -/
def presentationClass (hP : ∀ x : P, z • x = 0 → x = 0) : Ext.{u} X X' 2 :=
  (shortExact_base hp).extClass.comp (h.shortExact_kerSequence hp t ht hP).extClass rfl

omit h in
/-- The map onto `X` from the free `A`-module on its elements. -/
def freeCover (π : A →+* B) (X : ModuleCat.{u} B) : (X →₀ A) →ₛₗ[π] X :=
  (Finsupp.linearCombination B id).comp (Finsupp.mapRange.linearMap π.toSemilinearMap)

omit h in
/-- The value at a vector of the free module. -/
theorem freeCover_single (x : X) (a : A) : freeCover π X (Finsupp.single x a) = π a • x := by
  simp [freeCover]

/-- The **obstruction class** in `Ext²_B(X, X')` of a module `X` over the quotient `B = A / z A` by
a left regular normal element `z`, the obstruction to lifting `X` to `A / z² A`. Here `X'` is the
module `X` with the action twisted by `z`: the additive isomorphism `t : X → X'` satisfies
`t (b x) = a (t x)` if `a z = z b`. For a central element `z` it is `X` itself. Take an exact
sequence `0 → K → P → X → 0` of `A`-modules with `P` free. Then `0 → X' → B ⊗ K → B ⊗ P → X → 0` is
exact, and the class is the class of this sequence.

See more: standard textbooks
Convention: the free module is that on the elements of `X`; the class of an exact sequence of length two is the Yoneda product of the classes of two short exact sequences. -/
def obstructionClass : Ext.{u} X X' 2 :=
  h.presentationClass (p := freeCover π X)
    (fun x => ⟨Finsupp.single x 1, by rw [freeCover_single, map_one, one_smul]⟩) t ht
    fun _ hx => Finsupp.ext fun i => h.regular <|
      (DFunLike.congr_fun hx i).trans (mul_zero z).symm

end IsNormalQuotient

end Published3
