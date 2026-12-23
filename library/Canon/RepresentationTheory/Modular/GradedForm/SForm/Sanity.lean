import Canon.RepresentationTheory.Modular.GradedForm.SForm
import Mathlib.Algebra.Field.Rat

open CategoryTheory DirectSum
open scoped TensorProduct

universe u

namespace CombinatorialObject

variable {Ω Φ A : Type*} [CommRing A] {h : Φ → A} {up : Φ → Ω → Ω}

/-- For `γ ≠ β`, `M(λ,β)` is closed under `h_γ⁻¹`: `h_γ x ∈ M(λ,β)` implies `x ∈ M(λ,β)`. -/
theorem mem_sub_of_smul_mem (M : CombinatorialObject A h up) {l : Ω} {β γ : Φ} (hγ : γ ≠ β)
    {x : M.obj l × M.obj (up β l)} (hx : h γ • x ∈ M.sub l β) : x ∈ M.sub l β := by
  obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 ((M.map_smul_sub l β γ hγ).ge hx)
  have e1 : (h γ • LinearMap.id : M.obj l →ₗ[A] M.obj l) y.1 =
      (h γ • LinearMap.id : M.obj l →ₗ[A] M.obj l) x.1 := by
    simpa using congrArg Prod.fst e
  have e2 : (h γ • LinearMap.id : M.obj (up β l) →ₗ[A] M.obj (up β l)) y.2 =
      (h γ • LinearMap.id : M.obj (up β l) →ₗ[A] M.obj (up β l)) x.2 := by
    simpa using congrArg Prod.snd e
  rwa [← Prod.ext ((M.bijective_smul l γ).1 e1) ((M.bijective_smul (up β l) γ).1 e2)]

/-- Helper object over `A = ℤ`, one root `β`, one weight `∗` with `β↑∗ = ∗`, `h_β = 2`:
`M(∗) = ℚ` and `M(∗,β) = ℤ·(1,0)`. -/
@[reducible] def halfExample : CombinatorialObject.{0} ℤ (fun _ : Unit => (2 : ℤ))
    (fun _ _ : Unit => ()) where
  obj _ := ℚ
  bijective_smul _ _ := Function.bijective_iff_has_inverse.2 ⟨fun x => x / 2, fun x => by
    show (2 : ℤ) • x / 2 = x; rw [zsmul_eq_mul]; push_cast; ring, fun x => by
    show (2 : ℤ) • (x / 2) = x; rw [zsmul_eq_mul]; push_cast; ring⟩
  sub _ _ := Submodule.span ℤ {((1 : ℚ), (0 : ℚ))}
  map_smul_sub _ _ _ hγ := absurd (Subsingleton.elim _ _) hγ
  sub_le_ker_snd _ _ _ := Submodule.span_le.2 (by simp)

/-- `h_β` need not act invertibly on `M(λ,β)`: `2 · (1/2, 0) ∈ M(∗,β)` but `(1/2, 0) ∉ M(∗,β)`. -/
theorem halfExample_not_stable :
    (2 : ℤ) • ((1 / 2 : ℚ), (0 : ℚ)) ∈ halfExample.sub () () ∧
      ((1 / 2 : ℚ), (0 : ℚ)) ∉ halfExample.sub () () := by
  refine ⟨?_, fun hx => ?_⟩
  · have : (2 : ℤ) • ((1 / 2 : ℚ), (0 : ℚ)) = ((1 : ℚ), (0 : ℚ)) := by ext <;> norm_num
    rw [this]; exact Submodule.subset_span rfl
  · obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hx
    have h1 : (n : ℚ) = 1 / 2 := by simpa using congrArg Prod.fst hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [h1]; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega

/-- On a wall (`β↑λ = λ`), every element of `M(λ,β)` has second component `0`. -/
theorem snd_eq_zero_of_up_eq (M : CombinatorialObject A h up) {l : Ω} {β : Φ} (hl : up β l = l)
    {x : M.obj l × M.obj (up β l)} (hx : x ∈ M.sub l β) : x.2 = 0 := by
  simpa using M.sub_le_ker_snd l β hl hx

/-- The generators `(1 ⊗ x, 1 ⊗ y)`, `(x, y) ∈ M(λ,β)`, lie in `M_{A'}(λ,β)`. -/
theorem one_tmul_mem_baseChange_sub {A' : Type u} [CommRing A'] [Algebra A A']
    (M : CombinatorialObject.{u} A h up) {l : Ω} {β : Φ} {x : M.obj l × M.obj (up β l)}
    (hx : x ∈ M.sub l β) :
    ((1 : A') ⊗ₜ[A] x.1, (1 : A') ⊗ₜ[A] x.2) ∈ (M.baseChange A').sub l β :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- Extension of scalars to the zero ring gives zero modules. -/
theorem baseChange_obj_subsingleton {A' : Type u} [CommRing A'] [Algebra A A'] [Subsingleton A']
    (M : CombinatorialObject.{u} A h up) (l : Ω) : Subsingleton ((M.baseChange A').obj l) :=
  Module.subsingleton A' _

/-- `M_{A'}(λ,β)` is an `A'`-submodule: `(b ⊗ x, b ⊗ y) ∈ M_{A'}(λ,β)` for `b ∈ A'` and
`(x, y) ∈ M(λ,β)`. -/
theorem tmul_mem_baseChange_sub {A' : Type u} [CommRing A'] [Algebra A A']
    (M : CombinatorialObject.{u} A h up) {l : Ω} {β : Φ} {x : M.obj l × M.obj (up β l)}
    (hx : x ∈ M.sub l β) (b : A') :
    (b ⊗ₜ[A] x.1, b ⊗ₜ[A] x.2) ∈ (M.baseChange A').sub l β := by
  have := (M.baseChange A').sub l β |>.smul_mem b (Submodule.subset_span ⟨x, hx, rfl⟩)
  simpa only [Prod.smul_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using this

/-- `baseChangeFunctor` acts on morphisms by `b ⊗ x ↦ b ⊗ φ_λ(x)`. -/
theorem baseChangeFunctor_map_app_tmul {A' : Type u} [CommRing A'] [Algebra A A']
    {M N : CombinatorialObject.{u} A h up} (f : M ⟶ N) (l : Ω) (b : A') (x : M.obj l) :
    ((baseChangeFunctor A').map f).app l (b ⊗ₜ[A] x) = b ⊗ₜ[A] f.app l x :=
  LinearMap.baseChange_tmul _ _ _

/-- Sums of morphisms of `K(Ω,A)` are componentwise: `(φ + ψ)_λ = φ_λ + ψ_λ`. -/
theorem add_app {M N : CombinatorialObject A h up} (f g : M ⟶ N) (l : Ω) :
    (f + g).app l = f.app l + g.app l :=
  rfl

/-- The zero morphism of the preadditive category `K(Ω,A)` is zero in every component. -/
theorem zero_app {M N : CombinatorialObject A h up} (l : Ω) (x : M.obj l) :
    (0 : M ⟶ N).app l x = 0 :=
  rfl

/-- Scalars act componentwise on morphisms: `(a • φ)_λ = a • φ_λ`. -/
theorem smul_app {M N : CombinatorialObject A h up} (a : A) (f : M ⟶ N) (l : Ω) :
    (a • f).app l = a • f.app l :=
  rfl

/-- Composition in `K(Ω,A)` is `A`-bilinear: `(a • φ) ≫ ψ = a • (φ ≫ ψ) = φ ≫ (a • ψ)`. -/
theorem smul_comp_eq_comp_smul {M N P : CombinatorialObject A h up} (a : A) (f : M ⟶ N)
    (g : N ⟶ P) : (a • f) ≫ g = f ≫ (a • g) := by
  rw [Linear.smul_comp, Linear.comp_smul]

/-- A family in `homSubmodule M N` maps each `M(λ,β)` into `N(λ,β)`. -/
theorem homSubmodule_map_sub {M N : CombinatorialObject A h up}
    {φ : ∀ l, M.obj l →ₗ[A] N.obj l} (hφ : φ ∈ homSubmodule M N) {l : Ω} {β : Φ}
    {x : M.obj l × M.obj (up β l)} (hx : x ∈ M.sub l β) : (φ l x.1, φ (up β l) x.2) ∈ N.sub l β :=
  hφ l β x hx

/-- Extension of scalars is additive on morphisms. -/
theorem baseChangeFunctor_map_add {A' : Type u} [CommRing A'] [Algebra A A']
    {M N : CombinatorialObject.{u} A h up} (f g : M ⟶ N) :
    (baseChangeFunctor A').map (f + g) =
      (baseChangeFunctor A').map f + (baseChangeFunctor A').map g :=
  Hom.ext (funext fun l => LinearMap.baseChange_add (f.app l) (g.app l))

/-- Extension of scalars is `A`-linear on morphisms, `(a • φ)_{A'} = a • φ_{A'}`: it induces the map
`Hom_{K(Ω,A)}(M,N) ⊗_A A' → Hom_{K(Ω,A')}(M_{A'},N_{A'})` of 14.8(4). -/
theorem baseChangeFunctor_map_smul {A' : Type u} [CommRing A'] [Algebra A A']
    {M N : CombinatorialObject.{u} A h up} (a : A) (f : M ⟶ N) :
    (baseChangeFunctor A').map (a • f) = algebraMap A A' a • (baseChangeFunctor A').map f :=
  Hom.ext (funext fun l =>
    (LinearMap.baseChange_smul a (f.app l)).trans (algebraMap_smul A' a _).symm)

/-- An element of `M(λ,β)` with components in `N(λ)`, `N(β↑λ)` lies in the compatible `N(λ,β)`. -/
theorem mem_compatibleSubobject_sub (M : CombinatorialObject A h up)
    (N : ∀ l, Submodule A (M.obj l))
    (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) {l : Ω} {β : Φ}
    {x : M.obj l × M.obj (up β l)} (hx : x ∈ M.sub l β) (h1 : x.1 ∈ N l) (h2 : x.2 ∈ N (up β l)) :
    ((⟨x.1, h1⟩ : N l), (⟨x.2, h2⟩ : N (up β l))) ∈ (M.compatibleSubobject N hN).sub l β :=
  Submodule.mem_comap.2 hx

/-- Conversely every element of the compatible `N(λ,β)` lies in `M(λ,β)`. -/
theorem mem_sub_of_mem_compatibleSubobject_sub (M : CombinatorialObject A h up)
    (N : ∀ l, Submodule A (M.obj l)) (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) {l : Ω}
    {β : Φ} {y : N l × N (up β l)} (hy : y ∈ (M.compatibleSubobject N hN).sub l β) :
    ((y.1 : M.obj l), (y.2 : M.obj (up β l))) ∈ M.sub l β :=
  Submodule.mem_comap.1 hy

/-- The classes of an element of `M(λ,β)` lie in `(M/N)(λ,β)`. -/
theorem mk_mem_quotient_sub (M : CombinatorialObject A h up) (N : ∀ l, Submodule A (M.obj l))
    (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) {l : Ω} {β : Φ}
    {x : M.obj l × M.obj (up β l)} (hx : x ∈ M.sub l β) :
    ((Submodule.Quotient.mk x.1 : M.obj l ⧸ N l),
      (Submodule.Quotient.mk x.2 : M.obj (up β l) ⧸ N (up β l))) ∈ (M.quotient N hN).sub l β :=
  Submodule.mem_map.2 ⟨x, hx, rfl⟩

/-- The quotient by the whole object is zero. -/
theorem quotient_top_eq_zero (M : CombinatorialObject A h up)
    (hN : ∀ l γ, (⊤ : Submodule A (M.obj l)).map (h γ • LinearMap.id) = ⊤) (l : Ω)
    (y : (M.quotient (fun _ => ⊤) hN).obj l) : y = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).2 trivial

/-- The inclusion of a compatible subobject is a morphism of `K(Ω,A)`. -/
theorem exists_compatibleSubobject_ι (M : CombinatorialObject A h up)
    (N : ∀ l, Submodule A (M.obj l)) (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) :
    ∃ f : M.compatibleSubobject N hN ⟶ M, ∀ l (x : N l), f.app l x = x :=
  ⟨⟨fun l => (N l).subtype, fun _ _ _ hx => Submodule.mem_comap.1 hx⟩, fun _ _ => rfl⟩

/-- Universal property: a morphism `P ⟶ M` with image in `N` factors through the compatible
subobject on `N`. -/
theorem exists_lift_compatibleSubobject {M P : CombinatorialObject A h up}
    (N : ∀ l, Submodule A (M.obj l)) (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l)
    (f : P ⟶ M) (hf : ∀ l x, f.app l x ∈ N l) :
    ∃ g : P ⟶ M.compatibleSubobject N hN, ∀ l x, (g.app l x : M.obj l) = f.app l x :=
  ⟨⟨fun l => (f.app l).codRestrict (N l) (hf l), fun l β x hx =>
    Submodule.mem_comap.2 (f.map_sub l β x hx)⟩, fun _ _ => rfl⟩

/-- The projection onto a quotient is a morphism of `K(Ω,A)`. -/
theorem exists_quotient_π (M : CombinatorialObject A h up) (N : ∀ l, Submodule A (M.obj l))
    (hN : ∀ l γ, (N l).map (h γ • LinearMap.id) = N l) :
    ∃ f : M ⟶ M.quotient N hN, ∀ l x, f.app l x = Submodule.Quotient.mk x :=
  ⟨⟨fun l => (N l).mkQ, fun _ _ _ hx => Submodule.mem_map_of_mem hx⟩, fun _ _ => rfl⟩

/-- The quotient by the zero family is `M`. -/
theorem nonempty_quotient_bot_iso (M : CombinatorialObject A h up)
    (hN : ∀ l γ, (⊥ : Submodule A (M.obj l)).map (h γ • LinearMap.id) = ⊥) :
    Nonempty (M.quotient (fun _ => ⊥) hN ≅ M) := by
  refine ⟨{ hom := ⟨fun l => (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap,
              fun l β x hx => ?_⟩
            inv := ⟨fun l => (⊥ : Submodule A (M.obj l)).mkQ,
              fun _ _ _ hx => Submodule.mem_map_of_mem hx⟩
            hom_inv_id := Hom.ext <| funext fun l => LinearMap.ext fun t =>
              (Submodule.quotEquivOfEqBot ⊥ rfl).symm_apply_apply t
            inv_hom_id := Hom.ext <| funext fun l => LinearMap.ext fun t =>
              (Submodule.quotEquivOfEqBot (⊥ : Submodule A (M.obj l)) rfl).apply_symm_apply t }⟩
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  simpa only [LinearMap.prodMap_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe,
    Submodule.quotEquivOfEqBot_apply_mk] using hy

/-- The zero object of `K(Ω,A)`. -/
@[reducible] def zeroObj (A : Type*) [CommRing A] (h : Φ → A) (up : Φ → Ω → Ω) :
    CombinatorialObject.{u} A h up where
  obj _ := PUnit
  bijective_smul _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
  sub _ _ := ⊤
  map_smul_sub _ _ _ _ :=
    eq_top_iff.2 fun x _ => Submodule.mem_map.2 ⟨x, trivial, Subsingleton.elim _ _⟩
  sub_le_ker_snd _ _ _ _ _ := LinearMap.mem_ker.2 rfl

/-- An `A`-form of the zero object has zero base change: the fixed map `M'_{A'} → 0` is
invertible. -/
theorem Form.baseChange_eq_zero {A' : Type u} [CommRing A'] [Algebra A A']
    (F : Form A' h (zeroObj.{u} A' (algebraMap A A' ∘ h) up)) (l : Ω)
    (x : (F.obj.baseChange A').obj l) : x = 0 := by
  have e : F.iso.inv.app l (F.iso.hom.app l x) = x :=
    congrArg (fun f => Hom.app f l x) F.iso.hom_inv_id
  rw [← e, show F.iso.hom.app l x = 0 from rfl, map_zero]

/-- Every base change `N_{A'}` has the tautological form `(N, id)`. -/
theorem Form.nonempty_baseChange {A' : Type u} [CommRing A'] [Algebra A A']
    (N : CombinatorialObject.{u} A h up) : Nonempty (Form A' h (N.baseChange A')) :=
  ⟨⟨N, Iso.refl _⟩⟩

/-- The Coxeter system of type `A₁`: `W = ⟨s | s² = 1⟩`. -/
abbrev coxeterSystemA₁ := (CoxeterMatrix.A 1).toCoxeterSystem

/-- In type `A₁`, `W = {1, s}`. -/
theorem coxeterSystemA₁_cases (w : (CoxeterMatrix.A 1).Group) :
    w = 1 ∨ w = coxeterSystemA₁.simple 0 := by
  obtain ⟨ω, rfl⟩ := coxeterSystemA₁.wordProd_surjective w
  induction ω with
  | nil => exact Or.inl coxeterSystemA₁.wordProd_nil
  | cons i ω ih =>
    rw [coxeterSystemA₁.wordProd_cons, Subsingleton.elim i 0]
    rcases ih with e | e <;> rw [e]
    · exact Or.inr (mul_one _)
    · exact Or.inl (coxeterSystemA₁.simple_mul_simple_self 0)

instance : Finite (CoxeterMatrix.A 1).Group :=
  Set.finite_univ_iff.mp ((Set.toFinite {1, coxeterSystemA₁.simple 0}).subset fun w _ =>
    coxeterSystemA₁_cases w)

/-- `Ž_λ` has maximal length: `ℓ(w) ≤ ℓ(w₀)` for every `w`, read off the family `Z^w_λ = w`. -/
theorem length_le_zLongest {B W : Type*} [Group W] [Finite W] {cm : CoxeterMatrix B}
    (cs : CoxeterSystem cm W) (w : W) :
    cs.length w ≤ cs.length (zLongest cs (fun w (_ : Unit) => w) ()) :=
  (Set.exists_max_image (cs.parabolicSubgroup Set.univ : Set W) cs.length
    (Set.toFinite _) ⟨1, (cs.parabolicSubgroup Set.univ).one_mem⟩).choose_spec.2 w
    (by rw [CoxeterSystem.parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]
        exact Subgroup.mem_top w)

/-- In type `A₁`, `Ž_λ = Z^s_λ`: the longest element is the simple reflection. -/
theorem zLongest_a₁ {X C : Type*} (Z : (CoxeterMatrix.A 1).Group → X → C) (l : X) :
    zLongest coxeterSystemA₁ Z l = Z (coxeterSystemA₁.simple 0) l := by
  have hle := length_le_zLongest coxeterSystemA₁ (coxeterSystemA₁.simple 0)
  rw [coxeterSystemA₁.length_simple] at hle
  rcases coxeterSystemA₁_cases
      (zLongest coxeterSystemA₁ (fun w (_ : Unit) => w) ()) with e | e
  · rw [e, coxeterSystemA₁.length_one] at hle; omega
  · exact congrArg (Z · l) e

/-- `Ž_λ` and `Z_λ` differ in type `A₁` for the family `Z^w_λ = w`. -/
theorem zLongest_ne_zOne :
    zLongest coxeterSystemA₁ (fun w (_ : Unit) => w) () ≠ zOne (fun w (_ : Unit) => w) () := by
  rw [zLongest_a₁]
  intro e
  have := congrArg coxeterSystemA₁.length e
  rw [coxeterSystemA₁.length_simple, coxeterSystemA₁.length_one] at this
  exact one_ne_zero this

end CombinatorialObject

namespace CombinatorialObject

section BaseChange

variable {Ω Φ : Type*} {A : Type u} [CommRing A] {h : Φ → A} {up : Φ → Ω → Ω}

/-- Extension of scalars along `A = A` gives back `M`: `M_A ≅ M` in `K(Ω,A)`, by
`A ⊗_A M(λ) ≅ M(λ)` componentwise. -/
theorem nonempty_baseChange_self_iso (M : CombinatorialObject.{u} A h up) :
    Nonempty (M.baseChange A ≅ (M : CombinatorialObject.{u} A (algebraMap A A ∘ h) up)) := by
  refine ⟨{ hom := ⟨fun l => (TensorProduct.lid A (M.obj l)).toLinearMap, fun l β x hx => ?_⟩
            inv := ⟨fun l => (TensorProduct.lid A (M.obj l)).symm.toLinearMap,
              fun l β x hx => ?_⟩
            hom_inv_id := Hom.ext <| funext fun l => LinearMap.ext fun t =>
              (TensorProduct.lid A (M.obj l)).symm_apply_apply t
            inv_hom_id := Hom.ext <| funext fun l => LinearMap.ext fun t =>
              (TensorProduct.lid A (M.obj l)).apply_symm_apply t }⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]; exact hy
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact (M.sub l β).zero_mem
    | add x x' _ _ e e' =>
      simp only [Prod.fst_add, Prod.snd_add, map_add]; exact (M.sub l β).add_mem e e'
    | smul a x _ e =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul]; exact (M.sub l β).smul_mem a e
  · exact Submodule.subset_span ⟨x, hx, rfl⟩

end BaseChange

end CombinatorialObject

namespace GradedCombinatorialObject

variable {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A] {𝒜 : ℤ → σA} {h : Φ → A}
  {up : Φ → Ω → Ω}

/-- Homogeneity is for the diagonal grading: if `(x, y) ∈ M(λ,β)` with `x` of degree `i` and `y`
of degree `j ≠ i`, then `(x, 0) ∈ M(λ,β)`. -/
theorem fst_mem_sub_of_degree_ne (M : GradedCombinatorialObject 𝒜 h up) {l : Ω} {β : Φ}
    {x : M.obj l × M.obj (up β l)} (hx : x ∈ M.sub l β) {i j : ℤ} (hi : x.1 ∈ M.grading l i)
    (hj : x.2 ∈ M.grading (up β l) j) (hij : j ≠ i) :
    (x.1, (0 : M.obj (up β l))) ∈ M.sub l β := by
  have := M.homogeneous_sub l β x hx i
  rwa [decompose_of_mem_same (M.grading l) hi, decompose_of_mem_ne (M.grading (up β l)) hj hij]
    at this

/-- `A_j M(λ)_i ⊂ M(λ)_{j+i}`. -/
theorem smul_mem_grading (M : GradedCombinatorialObject 𝒜 h up) {l : Ω} {i j : ℤ} {a : A}
    (ha : a ∈ 𝒜 j) {x : M.obj l} (hx : x ∈ M.grading l i) : a • x ∈ M.grading l (j + i) :=
  SetLike.GradedSMul.smul_mem ha hx

/-- Morphisms of `K̃(Ω,A)` preserve degrees. -/
theorem forget_map_mem_grading {M N : GradedCombinatorialObject 𝒜 h up} (f : M ⟶ N) {l : Ω}
    {i : ℤ} {x : M.obj l} (hx : x ∈ M.grading l i) : (forget.map f).app l x ∈ N.grading l i :=
  f.map_grading l i x hx

/-- `b ⊗ x` has degree `i + j` for `b ∈ A'_j`, `x ∈ M(λ)_i`. -/
theorem tmul_mem_baseChangeGrading {A' σA' : Type*} [CommRing A'] [Algebra A A'] [SetLike σA' A']
    (𝒜' : ℤ → σA') (M : GradedCombinatorialObject 𝒜 h up) {l : Ω} {i j : ℤ} {b : A'}
    (hb : b ∈ 𝒜' j) {x : M.obj l} (hx : x ∈ M.grading l i) :
    b ⊗ₜ[A] x ∈ baseChangeGrading 𝒜' M l (i + j) :=
  AddSubgroup.subset_closure ⟨i, j, b, hb, x, hx, rfl, rfl⟩

/-- `1 ⊗ x` keeps the degree of `x` when `1 ∈ A'_0`. -/
theorem one_tmul_mem_baseChangeGrading {A' σA' : Type*} [CommRing A'] [Algebra A A']
    [SetLike σA' A'] (𝒜' : ℤ → σA') (h1 : (1 : A') ∈ 𝒜' 0) (M : GradedCombinatorialObject 𝒜 h up)
    {l : Ω} {i : ℤ} {x : M.obj l} (hx : x ∈ M.grading l i) :
    (1 : A') ⊗ₜ[A] x ∈ baseChangeGrading 𝒜' M l i := by
  simpa using tmul_mem_baseChangeGrading 𝒜' M h1 hx

/-- The shift convention of E.1(1): `M(r)(λ)_i = M(λ)_{i−r}`. -/
theorem mem_shift_grading (M : GradedCombinatorialObject 𝒜 h up) (r : ℤ) {l : Ω} {i : ℤ}
    {x : M.obj l} : x ∈ (M.shift r).grading l i ↔ x ∈ M.grading l (i - r) :=
  Iff.rfl

/-- `M(r)` has the same underlying object of `K(Ω,A)` as `M`. -/
theorem forget_obj_shift (M : GradedCombinatorialObject 𝒜 h up) (r : ℤ) :
    forget.obj (M.shift r) = forget.obj M :=
  rfl

/-- The degree-`i` component of `x` in `M(r)(λ)` is its degree-`(i − r)` component in `M(λ)`. -/
theorem decompose_shift (M : GradedCombinatorialObject 𝒜 h up) (r : ℤ) {l : Ω} (x : M.obj l)
    (i : ℤ) :
    (decompose ((M.shift r).grading l) x i : (M.shift r).obj l) =
      (decompose (M.grading l) x (i - r) : M.obj l) :=
  rfl

/-- §15.2(3): `Hom(M(r),N) = Hom(M,N)_r`, i.e. a morphism `M(r) → N` of `K̃(Ω,A)` sends
`M(λ)_j` into `N(λ)_{j+r}`. -/
theorem map_grading_of_shift {M N : GradedCombinatorialObject 𝒜 h up} {r : ℤ}
    (f : M.shift r ⟶ N) {l : Ω} {j : ℤ} {x : M.obj l} (hx : x ∈ M.grading l j) :
    f.toHom.app l x ∈ N.grading l (j + r) :=
  f.map_grading l (j + r) x (show x ∈ M.grading l (j + r - r) by rwa [add_sub_cancel_right])

/-- `M(0) ≅ M` in `K̃(Ω,A)`, by the identity. -/
theorem nonempty_shift_zero_iso (M : GradedCombinatorialObject 𝒜 h up) :
    Nonempty (M.shift 0 ≅ M) := by
  refine ⟨{ hom := ⟨𝟙 M.toCombinatorialObject, fun l i x hx => ?_⟩
            inv := ⟨𝟙 M.toCombinatorialObject, fun l i x hx => ?_⟩
            hom_inv_id := rfl
            inv_hom_id := rfl }⟩
  · have hx' : x ∈ M.grading l (i - 0) := hx
    rwa [sub_zero] at hx'
  · show x ∈ M.grading l (i - 0)
    rwa [sub_zero]

section BaseChange

variable [AddSubmonoidClass σA A] [GradedRing 𝒜] {A' : Type u} [CommRing A'] [Algebra A A']
  {σA' : Type*} [SetLike σA' A'] [AddSubmonoidClass σA' A'] {𝒜' : ℤ → σA'} [GradedRing 𝒜']
  {h𝒜 : ∀ i, ∀ a ∈ 𝒜 i, algebraMap A A' a ∈ 𝒜' i}

/-- The graded functor lifts the ungraded one: `baseChangeFunctor ⋙ forget = forget ⋙
CombinatorialObject.baseChangeFunctor`. -/
theorem baseChangeFunctor_comp_forget :
    baseChangeFunctor (h := h) (up := up) 𝒜' h𝒜 ⋙ forget =
      forget ⋙ CombinatorialObject.baseChangeFunctor A' :=
  rfl

/-- `b ⊗ x` (`b ∈ A'_j`, `x ∈ M(λ)_i`) is homogeneous of degree `i + j` in `M_{A'}(λ)`: its
other components vanish. -/
theorem decompose_tmul_of_ne (M : GradedCombinatorialObject.{u} 𝒜 h up) {l : Ω} {i j n : ℤ}
    {b : A'} (hb : b ∈ 𝒜' j) {x : M.obj l} (hx : x ∈ M.grading l i) (hn : i + j ≠ n) :
    (decompose ((M.baseChange 𝒜' h𝒜).grading l) (b ⊗ₜ[A] x) n : (M.baseChange 𝒜' h𝒜).obj l) =
      0 :=
  decompose_of_mem_ne _ (AddSubgroup.subset_closure ⟨i, j, b, hb, x, hx, rfl, rfl⟩) hn

/-- The components of `1 ⊗ x` in `M_{A'}(λ)` are the `1 ⊗ x_n`. -/
theorem decompose_one_tmul (M : GradedCombinatorialObject.{u} 𝒜 h up) {l : Ω} (x : M.obj l)
    (n : ℤ) :
    (decompose ((M.baseChange 𝒜' h𝒜).grading l)
      ((1 : A') ⊗ₜ[A] x : (M.baseChange 𝒜' h𝒜).obj l) n : (M.baseChange 𝒜' h𝒜).obj l) =
      (1 : A') ⊗ₜ[A] (decompose (M.grading l) x n : M.obj l) := by
  let _ := baseChangeDecomposition 𝒜' h𝒜 M l
  change (decompose (baseChangeGrading 𝒜' M l) ((1 : A') ⊗ₜ[A] x) n : A' ⊗[A] M.obj l) = _
  induction x using Decomposition.inductionOn (M.grading l) with
  | zero => simp only [TensorProduct.tmul_zero, decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  | @homogeneous i y =>
    have hy : (1 : A') ⊗ₜ[A] (y : M.obj l) ∈ baseChangeGrading 𝒜' M l i :=
      AddSubgroup.subset_closure ⟨i, 0, 1, SetLike.GradedOne.one_mem, y, y.2, add_zero i, rfl⟩
    by_cases hn : i = n
    · subst hn; rw [decompose_of_mem_same _ hy, decompose_of_mem_same _ y.2]
    · rw [decompose_of_mem_ne _ hy hn, decompose_of_mem_ne _ y.2 hn, TensorProduct.tmul_zero]
  | add y y' e e' =>
    simp only [TensorProduct.tmul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
      e, e']

end BaseChange

end GradedCombinatorialObject

namespace GradedCombinatorialObject

variable {Ω Φ : Type*} {A σA : Type u} [CommRing A] [SetLike σA A] [AddSubmonoidClass σA A]
  {𝒜 : ℤ → σA} [GradedRing 𝒜] {h : Φ → A} {up : Φ → Ω → Ω}

/-- For `A' = A`, `𝒜' = 𝒜`, `A ⊗_A M(λ) ≅ M(λ)` carries the degree-`n` piece of `M_A(λ)` into
`M(λ)_n`. -/
theorem lid_mem_grading_baseChange_self (M : GradedCombinatorialObject.{u} 𝒜 h up) {l : Ω}
    {n : ℤ} {t : A ⊗[A] M.obj l} (ht : t ∈ (M.baseChange 𝒜 fun _ _ ha => ha).grading l n) :
    TensorProduct.lid A (M.obj l) t ∈ M.grading l n := by
  change t ∈ baseChangeGrading 𝒜 M l n at ht
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨i, j, b, hb, x, hx, rfl, rfl⟩ := ht
    rw [TensorProduct.lid_tmul, add_comm]
    exact SetLike.GradedSMul.smul_mem hb hx
  | zero => rw [map_zero]; exact zero_mem _
  | add t t' _ _ e e' => rw [map_add]; exact add_mem e e'
  | neg t _ e => rw [map_neg]; exact neg_mem e

end GradedCombinatorialObject

namespace SymmetricAlgebra

variable {k V Ω Φ : Type*} [CommRing k] [AddCommGroup V] [Module k V] {root : Φ → V}
  {up : Φ → Ω → Ω}

/-- `deg h_α = 2`: `h_α M(λ)_i ⊂ M(λ)_{2+i}` in `K(Ω,S)`. -/
theorem root_smul_mem_grading (M : SymmetricAlgebra.GradedCombinatorialObject.{u} k V root up)
    {l : Ω} {i : ℤ} {x : M.obj l} (hx : x ∈ M.grading l i) (α : Φ) :
    ι k V (root α) • x ∈ M.grading l (2 + i) := by
  have hα : ι k V (root α) ∈ doubledIntGrading k V 2 := Submodule.mem_iSup_of_mem 1 <|
    Submodule.mem_iSup_of_mem (by norm_num) <| by rw [pow_one]; exact LinearMap.mem_range_self _ _
  exact SetLike.GradedSMul.smul_mem hα hx

/-- Scalars `c ∈ k` have degree `0` in `K(Ω,S)`. -/
theorem algebraMap_smul_mem_grading (M : SymmetricAlgebra.GradedCombinatorialObject.{u} k V root up)
    {l : Ω} {i : ℤ} {x : M.obj l} (hx : x ∈ M.grading l i) (c : k) :
    algebraMap k (SymmetricAlgebra k V) c • x ∈ M.grading l (0 + i) := by
  have hc : algebraMap k (SymmetricAlgebra k V) c ∈ doubledIntGrading k V 0 :=
    Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
      rw [pow_zero]; exact Submodule.algebraMap_mem c
  exact SetLike.GradedSMul.smul_mem hc hx

end SymmetricAlgebra

namespace CombinatorialObject.GradedForm

variable {Ω Φ A σA : Type*} [CommRing A] [SetLike σA A] {𝒜 : ℤ → σA} {h : Φ → A}
  {up : Φ → Ω → Ω} {A' : Type u} [CommRing A'] [Algebra A A']
  {M : CombinatorialObject.{u} A' (algebraMap A A' ∘ h) up}

/-- The graded form carries the grading of `𝒜`: `A_j M̃(λ)_i ⊂ M̃(λ)_{j+i}`. -/
theorem smul_mem_grading (F : GradedForm A' 𝒜 M) {l : Ω} {i j : ℤ} {a : A} (ha : a ∈ 𝒜 j)
    {x : F.obj.obj l} (hx : x ∈ F.obj.grading l i) : a • x ∈ F.obj.grading l (j + i) :=
  SetLike.GradedSMul.smul_mem ha hx

/-- A graded form of the zero object has zero base change. -/
theorem baseChange_eq_zero (F : GradedForm A' 𝒜 (zeroObj.{u} A' (algebraMap A A' ∘ h) up))
    (l : Ω) (x : (F.obj.toCombinatorialObject.baseChange A').obj l) : x = 0 := by
  have e : F.iso.inv.app l (F.iso.hom.app l x) = x :=
    congrArg (fun f => Hom.app f l x) F.iso.hom_inv_id
  rw [← e, show F.iso.hom.app l x = 0 from rfl, map_zero]

/-- Every base change `Ñ_{A'}` of a graded object has the tautological graded form `(Ñ, id)`. -/
theorem nonempty_baseChange (N : GradedCombinatorialObject.{u} 𝒜 h up) :
    Nonempty (GradedForm A' 𝒜 (N.toCombinatorialObject.baseChange A')) :=
  ⟨⟨N, Iso.refl _⟩⟩

/-- If `(M̃, φ)` is a graded form of `M`, so is `(M̃(r), φ)` for every `r ∈ ℤ` (§15.5). -/
theorem exists_shift (F : GradedForm A' 𝒜 M) (r : ℤ) :
    ∃ G : GradedForm A' 𝒜 M, G.obj = F.obj.shift r :=
  ⟨⟨F.obj.shift r, F.iso⟩, rfl⟩

/-- A permissible filtration forces the zero family into `adm` (from `M̃_0 = 0`). -/
theorem PermissibleFiltration.bot_mem_adm {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} {r : ℕ} (P : PermissibleFiltration F adm r) :
    (fun _ => ⊥) ∈ adm := by
  have := P.mem_adm 0
  simpa only [P.term_zero, Pi.bot_apply, Submodule.baseChange_bot, Submodule.map_bot] using this

/-- A permissible filtration forces the whole family into `adm` (from `M̃_r = M̃`). -/
theorem PermissibleFiltration.top_mem_adm {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} {r : ℕ} (P : PermissibleFiltration F adm r) :
    (fun _ => ⊤) ∈ adm := by
  have := P.mem_adm (Fin.last r)
  simp only [P.term_last, Pi.top_apply, Submodule.baseChange_top, Submodule.map_top] at this
  convert this using 2 with l
  refine (LinearMap.range_eq_top.2 fun y => ⟨F.iso.inv.app l y, ?_⟩).symm
  exact congrArg (fun f => Hom.app f l y) F.iso.inv_hom_id

/-- With no admissible family there is no permissible filtration. -/
theorem PermissibleFiltration.isEmpty_of_adm_empty {F : GradedForm A' 𝒜 M} {r : ℕ} :
    IsEmpty (PermissibleFiltration F ∅ r) :=
  ⟨fun P => P.bot_mem_adm⟩

/-- A permissible filtration of length `0` forces `M̃ = 0`. -/
theorem PermissibleFiltration.eq_zero_of_length_zero {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} (P : PermissibleFiltration F adm 0) (l : Ω)
    (x : F.obj.obj l) : x = 0 := by
  have h0 : x ∈ P.term 0 l := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, P.term_last]; simp
  simpa [P.term_zero] using h0

/-- The terms of a permissible filtration contain the homogeneous components of their elements. -/
theorem PermissibleFiltration.decompose_mem {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} {r : ℕ} (P : PermissibleFiltration F adm r)
    (i : Fin (r + 1)) (l : Ω) {x : F.obj.obj l} (hx : x ∈ P.term i l) (n : ℤ) :
    (decompose (F.obj.grading l) x n : F.obj.obj l) ∈ P.term i l :=
  P.isHomogeneous i l n hx

/-- Every permissible filtration of length `0` is a `Z`-filtration. -/
theorem PermissibleFiltration.isZFiltration_of_length_zero {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} (P : PermissibleFiltration F adm 0) {X : Type*}
    (Z : X → GradedCombinatorialObject.{u} 𝒜 h up) : P.IsZFiltration Z :=
  fun i => i.elim0

/-- In a `Z`-filtration of length one whose `Z̃_μ(λ)` are all zero, `M̃(λ) = 0`. -/
theorem PermissibleFiltration.IsZFiltration.eq_zero {F : GradedForm A' 𝒜 M}
    {adm : Set (∀ l, Submodule A' (M.obj l))} {P : PermissibleFiltration F adm 1} {X : Type*}
    {Z : X → GradedCombinatorialObject.{u} 𝒜 h up} (hP : P.IsZFiltration Z) (l : Ω)
    (hZ : ∀ μ (z : (Z μ).obj l), z = 0) (x : F.obj.obj l) : x = 0 := by
  obtain ⟨μ, ⟨e⟩⟩ := hP 0
  have hx1 : x ∈ P.term (0 : Fin 1).succ l := by
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, P.term_last]; simp
  have hsub : ∀ y, e.hom.app l y = e.hom.app l 0 → y = 0 := fun y hy => by
    have ha : e.inv.app l (e.hom.app l y) = y := congrArg (fun f => Hom.app f l y) e.hom_inv_id
    rw [← ha, hy, map_zero, map_zero]
  have hy := hsub ⟨Submodule.Quotient.mk x, Submodule.mem_map_of_mem hx1⟩
    ((hZ μ _).trans (hZ μ _).symm)
  have hx0 : x ∈ P.term (0 : Fin 1).castSucc l :=
    (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hy)
  rw [show (0 : Fin 1).castSucc = 0 from rfl, P.term_zero] at hx0
  simpa using hx0

end CombinatorialObject.GradedForm

