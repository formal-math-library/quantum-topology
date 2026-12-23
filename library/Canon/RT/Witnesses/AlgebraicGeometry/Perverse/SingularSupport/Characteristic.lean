import Canon.AlgebraicGeometry.Perverse.SingularSupport.Characteristic
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Characteristic.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Pi.Monoidal

universe u

open CategoryTheory MonoidalCategory
open Limits Pretriangulated Triangulated DirectSum

noncomputable section

namespace
  RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Characteristic

/-- `ℚ`-vector spaces. -/
abbrev Q : Type 1 :=
  ModuleCat.{0} ℚ

/-- The trivial shift `X⟦n⟧ = X`. -/
def trivialShiftCore (D : Type*) [Category D] :
    ShiftMkCore D ℤ where
  F _ := 𝟭 D
  zero := Iso.refl _
  add _ _ := Iso.refl _

instance : HasShift Q ℤ :=
  hasShiftMk Q ℤ (trivialShiftCore Q)

instance (m : ℤ) : (shiftFunctor Q m).Additive :=
  inferInstanceAs (𝟭 Q).Additive

/-- Exactness of `A → B → C` in `Q`. -/
def Ex {L M N : Q} (p : L ⟶ M) (q : M ⟶ N) : Prop :=
  Function.Exact p.hom q.hom

/-- Exactness is invariant under a ladder of isomorphisms. -/
theorem ex_of_iso {A₀ B₀ C₀ A₁ B₁ C₁ : Q}
    {p₀ : A₀ ⟶ B₀} {q₀ : B₀ ⟶ C₀} {p₁ : A₁ ⟶ B₁} {q₁ : B₁ ⟶ C₁}
    (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁) (c : C₀ ⟶ C₁)
    [IsIso a] [IsIso b] [IsIso c]
    (sqL : p₀ ≫ b = a ≫ p₁) (sqR : q₀ ≫ c = b ≫ q₁)
    (ex₁ : Ex p₁ q₁) : Ex p₀ q₀ := by
  -- isomorphisms are injective on elements
  have back {M N : Q} (i : M ⟶ N) [IsIso i] (m : M) : (inv i).hom (i.hom m) = m :=
    congrArg (fun k => k.hom m) (IsIso.hom_inv_id i)
  have inj {M N : Q} (i : M ⟶ N) [IsIso i] (m m' : M) (hm : i.hom m = i.hom m') :
      m = m' := by
    rw [← back i m, hm, back i m']
  -- the two squares, on elements
  have elL (s : A₀) : b.hom (p₀.hom s) = p₁.hom (a.hom s) :=
    congrArg (fun k => k.hom s) sqL
  have elR (t : B₀) : c.hom (q₀.hom t) = q₁.hom (b.hom t) :=
    congrArg (fun k => k.hom t) sqR
  have lift (s : A₁) : a.hom ((inv a).hom s) = s :=
    congrArg (fun k => k.hom s) (IsIso.inv_hom_id a)
  intro t
  constructor
  · intro ht
    have vanish : q₁.hom (b.hom t) = 0 := by rw [← elR, ht, map_zero]
    obtain ⟨s, hs⟩ := (ex₁ (b.hom t)).1 vanish
    have same : b.hom (p₀.hom ((inv a).hom s)) = b.hom t := by rw [elL, lift, hs]
    exact ⟨(inv a).hom s, inj b _ _ same⟩
  · rintro ⟨s, rfl⟩
    have vanish : c.hom (q₀.hom (p₀.hom s)) = 0 := by
      rw [elR, elL]
      exact (ex₁ _).2 ⟨_, rfl⟩
    exact inj c _ _ (vanish.trans (map_zero c.hom).symm)

/-- Exactness does not see the sign of the first map. -/
theorem ex_neg_left {L M N : Q} {p : L ⟶ M} {q : M ⟶ N} :
    Ex (-p) q ↔ Ex p q := by
  have flip (k : L ⟶ M) (hk : Ex k q) : Ex (-k) q := by
    intro m
    refine (hk m).trans ⟨?_, ?_⟩
    · rintro ⟨l, hl⟩
      refine ⟨-l, ?_⟩
      show -(k.hom (-l)) = m
      rw [map_neg, neg_neg, hl]
    · rintro ⟨l, hl⟩
      refine ⟨-l, ?_⟩
      rw [map_neg]
      exact hl
  refine ⟨fun hneg => ?_, flip p⟩
  have twice := flip (-p) hneg
  rwa [neg_neg] at twice

/-- Exactness does not see the sign of the second map. -/
theorem ex_neg_right {L M N : Q} {p : L ⟶ M} {q : M ⟶ N} :
    Ex p (-q) ↔ Ex p q := by
  have same (m : M) : (-q).hom m = 0 ↔ q.hom m = 0 := by
    show -(q.hom m) = 0 ↔ q.hom m = 0
    exact neg_eq_zero
  exact ⟨fun E m => (same m).symm.trans (E m), fun E m => (same m).trans (E m)⟩

/-- The cone of `f : X → Y`, `coker f ⊕ ker f`. -/
def coneQ {S T : Q} (k : S ⟶ T) : Q :=
  ModuleCat.of ℚ
    ((T ⧸ LinearMap.range k.hom) × LinearMap.ker k.hom)

/-- The map `Y → cone f`. -/
def coneQ₂ {S T : Q} (k : S ⟶ T) : T ⟶ coneQ k :=
  ModuleCat.ofHom
    (LinearMap.prod (LinearMap.range k.hom).mkQ 0)

/-- The map `cone f → X`. -/
def coneQ₃ {S T : Q} (k : S ⟶ T) : coneQ k ⟶ S :=
  ModuleCat.ofHom
    ((LinearMap.ker k.hom).subtype ∘ₗ LinearMap.snd _ _ _)

/-- The cone triangle `X → Y → coker f ⊕ ker f → X` is exact. -/
theorem coneQ_exact {S T : Q} (k : S ⟶ T) :
    Ex k (coneQ₂ k) ∧ Ex (coneQ₂ k) (coneQ₃ k) ∧ Ex (coneQ₃ k) k := by
  refine ⟨fun t => ?_, fun w => ?_, fun s => ⟨fun hs => ⟨(0, ⟨s, hs⟩), rfl⟩, ?_⟩⟩
  · change ((Submodule.Quotient.mk t : T ⧸ LinearMap.range k.hom),
      (0 : LinearMap.ker k.hom)) = 0 ↔ t ∈ Set.range k.hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun m => LinearMap.mem_range.1 m.1, fun m => ⟨LinearMap.mem_range.2 m, rfl⟩⟩
  · change ((w.2 : S) = 0 ↔ _)
    refine ⟨fun hw => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := Submodule.mkQ_surjective _ w.1
      exact ⟨t, Prod.ext ht (Subtype.ext hw.symm)⟩
    · rintro ⟨t, rfl⟩
      rfl
  · rintro ⟨w, rfl⟩
    exact w.2.2

/-- (TR3) at one vertex: a map of exact rows extends, via a complement of `range g`. -/
theorem fill {K L M K₁ L₁ R S T R₁ S₁ : Q}
    {i : K ⟶ L} {j : L ⟶ M} {k : M ⟶ K₁} {i₁ : K₁ ⟶ L₁}
    {p : R ⟶ S} {q : S ⟶ T} {r : T ⟶ R₁} {p₁ : R₁ ⟶ S₁}
    (α : K ⟶ R) (β : L ⟶ S) (α₁ : K₁ ⟶ R₁) (β₁ : L₁ ⟶ S₁)
    (exL : Ex i j) (exM : Ex j k) (exK : Ex k i₁)
    (exS : Ex p q) (exT : Ex q r) (exR : Ex r p₁)
    (sq : i ≫ β = α ≫ p) (sq₁ : i₁ ≫ β₁ = α₁ ≫ p₁) :
    ∃ γ : M ⟶ T, j ≫ γ = β ≫ q ∧ k ≫ α₁ = γ ≫ r := by
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range j.hom)
  -- on `range j`: lift to `L`, then apply `β` and `q`
  obtain ⟨τ, hτ⟩ := LinearMap.exists_rightInverse_of_surjective j.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let γ₁ : LinearMap.range j.hom →ₗ[ℚ] T := q.hom ∘ₗ β.hom ∘ₗ τ
  have onRange (v : LinearMap.range j.hom) (l : L) (hv : j.hom l = (v : M)) :
      γ₁ v = q.hom (β.hom l) := by
    have hτv : j.hom (τ v) = (v : M) := congrArg Subtype.val (LinearMap.congr_fun hτ v)
    obtain ⟨x, hx⟩ := (exL (τ v - l)).1 (by rw [map_sub, hτv, hv, sub_self])
    have comm : β.hom (i.hom x) = p.hom (α.hom x) :=
      congrArg (fun φ => φ.hom x) sq
    have diff : q.hom (β.hom (τ v - l)) = 0 := by
      rw [← hx, comm]
      exact (exS _).2 ⟨_, rfl⟩
    rw [map_sub, map_sub, sub_eq_zero] at diff
    exact diff
  -- on the complement: lift `α₁ ∘ k` through `r`
  have lands (n : N) : α₁.hom (k.hom n) ∈ LinearMap.range r.hom := by
    have comm : β₁.hom (i₁.hom (k.hom n)) = p₁.hom (α₁.hom (k.hom n)) :=
      congrArg (fun φ => φ.hom (k.hom n)) sq₁
    refine (exR _).1 ?_
    rw [← comm, (exK _).2 ⟨_, rfl⟩, map_zero]
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective r.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let γ₂ : N →ₗ[ℚ] T :=
    σ ∘ₗ (α₁.hom ∘ₗ k.hom ∘ₗ N.subtype).codRestrict _ lands
  have onCompl (n : N) : r.hom (γ₂ n) = α₁.hom (k.hom n) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hσ ⟨α₁.hom (k.hom n), lands n⟩)
  -- glue the two pieces
  let glued := LinearMap.ofIsCompl hN γ₁ γ₂
  have gluedL (l : L) : glued (j.hom l) = q.hom (β.hom l) := by
    rw [← onRange ⟨j.hom l, ⟨l, rfl⟩⟩ l rfl]
    exact LinearMap.ofIsCompl_apply_left hN ⟨j.hom l, ⟨l, rfl⟩⟩
  have gluedR (n : N) : glued (n : M) = γ₂ n := by
    simp [glued, LinearMap.ofIsCompl_apply_right]
  refine ⟨ModuleCat.ofHom glued, ModuleCat.hom_ext (LinearMap.ext fun l => ?_),
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_)⟩
  · show glued (j.hom l) = q.hom (β.hom l)
    exact gluedL l
  · have hm : m ∈ LinearMap.range j.hom ⊔ N := by
      rw [hN.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨l, rfl⟩, n, hn, rfl⟩ := Submodule.mem_sup.1 hm
    show α₁.hom (k.hom (j.hom l + n)) = r.hom (glued (j.hom l + n))
    have kj : k.hom (j.hom l) = 0 := (exM _).2 ⟨_, rfl⟩
    have rq : r.hom (q.hom (β.hom l)) = 0 := (exT _).2 ⟨_, rfl⟩
    have gn : glued n = γ₂ ⟨n, hn⟩ := gluedR ⟨n, hn⟩
    rw [map_add k.hom, kj, zero_add, map_add glued, gluedL, map_add r.hom, rq, zero_add, gn]
    exact (onCompl ⟨n, hn⟩).symm

/-- An exact triangle `A → B → C → A` of vector spaces. -/
def ExTri {L M N : Q} (p : L ⟶ M) (q : M ⟶ N) (r : N ⟶ L) : Prop :=
  Ex p q ∧ Ex q r ∧ Ex r p

/-- A triangle isomorphic to an exact one is exact. -/
theorem exTri_of_iso {A₀ B₀ C₀ A₁ B₁ C₁ : Q}
    {p₀ : A₀ ⟶ B₀} {q₀ : B₀ ⟶ C₀} {r₀ : C₀ ⟶ A₀}
    {p₁ : A₁ ⟶ B₁} {q₁ : B₁ ⟶ C₁} {r₁ : C₁ ⟶ A₁}
    (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁) (c : C₀ ⟶ C₁)
    [IsIso a] [IsIso b] [IsIso c]
    (sqp : p₀ ≫ b = a ≫ p₁) (sqq : q₀ ≫ c = b ≫ q₁) (sqr : r₀ ≫ a = c ≫ r₁)
    (tri : ExTri p₁ q₁ r₁) : ExTri p₀ q₀ r₀ :=
  ⟨ex_of_iso a b c sqp sqq tri.1, ex_of_iso b c a sqq sqr tri.2.1,
    ex_of_iso c a b sqr sqp tri.2.2⟩

/-- `X → X → 0 → X` is exact. -/
theorem exTri_contractible (M O : Q) (hO : IsZero O) (q : M ⟶ O) (r : O ⟶ M) :
    ExTri (𝟙 M) q r := by
  have triv (o : O) : o = 0 :=
    congrArg (fun φ => φ.hom o) (hO.eq_of_src (𝟙 O) 0)
  have rzero (o : O) : r.hom o = 0 := by
    rw [triv o]
    exact map_zero r.hom
  refine ⟨?_, ?_, ?_⟩
  · intro m
    exact ⟨fun _ => ⟨m, rfl⟩, fun _ => triv _⟩
  · intro o
    exact ⟨fun _ => ⟨0, (triv _).trans (triv o).symm⟩, fun _ => rzero o⟩
  · intro m
    constructor
    · intro hm
      have hm' : m = 0 := hm
      exact ⟨0, (rzero 0).trans hm'.symm⟩
    · rintro ⟨o, rfl⟩
      show r.hom o = 0
      exact rzero o

/-- Rotation invariance of exact triangles. -/
theorem exTri_rotate_iff {L M N : Q} (p : L ⟶ M) (q : M ⟶ N) (r : N ⟶ L) :
    ExTri p q r ↔ ExTri q r (-p) := by
  constructor
  · rintro ⟨e₁, e₂, e₃⟩
    exact ⟨e₂, ex_neg_right.2 e₃, ex_neg_left.2 e₁⟩
  · rintro ⟨e₂, e₃, e₁⟩
    exact ⟨ex_neg_left.1 e₁, e₂, ex_neg_right.1 e₃⟩

instance : Pretriangulated Q where
  distinguishedTriangles := {S | ExTri S.mor₁ S.mor₂ S.mor₃}
  isomorphic_distinguished S₁ hS S₂ e := by
    have i₁ : IsIso e.hom.hom₁ := inferInstanceAs (IsIso (Triangle.π₁.mapIso e).hom)
    have i₂ : IsIso e.hom.hom₂ := inferInstanceAs (IsIso (Triangle.π₂.mapIso e).hom)
    have i₃ : IsIso e.hom.hom₃ := inferInstanceAs (IsIso (Triangle.π₃.mapIso e).hom)
    exact exTri_of_iso e.hom.hom₁ e.hom.hom₂ e.hom.hom₃ e.hom.comm₁ e.hom.comm₂ e.hom.comm₃ hS
  contractible_distinguished V := exTri_contractible V _ (isZero_zero Q) _ _
  distinguished_cocone_triangle k := ⟨coneQ k, coneQ₂ k, coneQ₃ k, coneQ_exact k⟩
  rotate_distinguished_triangle S := exTri_rotate_iff S.mor₁ S.mor₂ S.mor₃
  complete_distinguished_triangle_morphism S₁ S₂ H₁ H₂ a b sq :=
    fill a b a b H₁.1 H₁.2.1 H₁.2.2 H₂.1 H₂.2.1 H₂.2.2 sq sq

section Compact

variable {J : Type} (V : J → Q) [HasCoproduct V]

/-- The projection `∐ Y → Y j`, zero on the other summands. -/
def projC [DecidableEq J] (b : J) : ∐ V ⟶ V b :=
  Sigma.desc fun a => if e : a = b then eqToHom (congrArg V e) else 0

/-- `projC` on a summand. -/
theorem ι_projC [DecidableEq J] (a b : J) :
    Sigma.ι V a ≫ projC V b =
      if e : a = b then eqToHom (congrArg V e) else 0 := by
  unfold projC
  rw [Sigma.ι_desc]

/-- The `j`-th component of `∑ gᵢ ≫ ιᵢ` is `g j`. -/
theorem toAddMonoid_comp_projC [DecidableEq J] (E : Q) (s : ⨁ a, (E ⟶ V a)) (b : J) :
    (toAddMonoid fun a => Preadditive.rightComp E (Sigma.ι V a)) s ≫ projC V b = s b := by
  induction s using DirectSum.induction_on with
  | zero =>
    rw [map_zero, Limits.zero_comp, DirectSum.zero_apply]
  | add s₁ s₂ h₁ h₂ => rw [map_add, Preadditive.add_comp, h₁, h₂, DirectSum.add_apply]
  | of a x =>
    rw [toAddMonoid_of]
    change (x ≫ Sigma.ι V a) ≫ projC V b = _
    rw [Category.assoc, ι_projC]
    by_cases hab : a = b
    · subst hab
      rw [dif_pos rfl, eqToHom_refl,
        Category.comp_id, DirectSum.of_eq_same]
    · have off := DirectSum.of_eq_of_ne (β := fun c => E ⟶ V c) a b x (Ne.symm hab)
      rw [dif_neg hab, Limits.comp_zero]
      exact off.symm

/-- The idempotent `∑_{i ∈ F} projᵢ ≫ ιᵢ` of `∐ Y`. -/
def epsC [DecidableEq J] (F : Finset J) : ∐ V ⟶ ∐ V := ∑ a ∈ F, projC V a ≫ Sigma.ι V a

/-- `epsC F` is the identity on the summands in `F`. -/
theorem ι_epsC [DecidableEq J] {F : Finset J} {b : J} (hb : b ∈ F) :
    Sigma.ι V b ≫ epsC V F = Sigma.ι V b := by
  rw [epsC, Preadditive.comp_sum]
  refine (Finset.sum_eq_single_of_mem b hb ?_).trans ?_
  · intro a _ hab
    rw [← Category.assoc, ι_projC, dif_neg (Ne.symm hab), Limits.zero_comp]
  · rw [← Category.assoc, ι_projC, dif_pos rfl,
      eqToHom_refl, Category.id_comp]

/-- The span of the images of the summands. -/
def spanC : Submodule ℚ (∐ V : Q) := ⨆ a, LinearMap.range (Sigma.ι V a).hom

/-- A coproduct is spanned by the images of the summands (the quotient by the span
receives the zero map from every summand, so it is zero). -/
theorem spanC_eq_top : spanC V = ⊤ := by
  have inside (a : J) (v : V a) : (Sigma.ι V a).hom v ∈ spanC V :=
    Submodule.mem_iSup_of_mem a (LinearMap.mem_range_self _ v)
  let quo : ∐ V ⟶ ModuleCat.of ℚ ((∐ V : Q) ⧸ spanC V) := ModuleCat.ofHom (spanC V).mkQ
  have hquo : quo = 0 := by
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [Limits.comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (spanC V).mkQ ((Sigma.ι V a).hom v) = 0
    rw [Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    exact inside a v
  refine Submodule.eq_top_iff'.2 fun w => ?_
  have hw := congrArg (fun φ => φ.hom w) hquo
  change (spanC V).mkQ w = 0 at hw
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw

/-- Every element of a coproduct is fixed by `epsC F` for `F` large. -/
theorem exists_finset_epsC [DecidableEq J] (w : (∐ V : Q)) :
    ∃ S : Finset J, ∀ F, S ⊆ F → (epsC V F).hom w = w := by
  have hw : w ∈ spanC V := by
    rw [spanC_eq_top]
    exact Submodule.mem_top
  obtain ⟨S, hS⟩ := Submodule.mem_iSup_iff_exists_finset.1 hw
  refine ⟨S, fun F hF => ?_⟩
  have fixed (a : J) (ha : a ∈ S) (v : V a) :
      (epsC V F).hom ((Sigma.ι V a).hom v) = (Sigma.ι V a).hom v :=
    congrArg (fun φ => φ.hom v) (ι_epsC V (hF ha))
  have below : (⨆ a ∈ S, LinearMap.range (Sigma.ι V a).hom) ≤
      LinearMap.ker ((epsC V F).hom - LinearMap.id) := by
    refine iSup₂_le fun a ha => ?_
    rintro _ ⟨v, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact fixed a ha v
  have killed := LinearMap.mem_ker.1 (below hS)
  rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at killed

end Compact

/-- A finite-dimensional space is compact: a map into a coproduct factors through a
finite sub-coproduct. -/
theorem isHomCoproductCompact_of_finite (E : Q) [Module.Finite ℚ E] :
    IsHomCoproductCompact E := by
  intro J _ V _
  refine ⟨fun s s' hs => DFinsupp.ext fun b => ?_, fun m => ?_⟩
  · -- injectivity: compare components
    have comp := toAddMonoid_comp_projC V E s b
    rw [hs, toAddMonoid_comp_projC V E s' b] at comp
    exact comp.symm
  · -- surjectivity: finitely many summands suffice for a finite generating set
    obtain ⟨T, hT⟩ := (inferInstance : Module.Finite ℚ E).fg_top
    choose supp hsupp using fun v : E => exists_finset_epsC V (m.hom v)
    let F := T.biUnion supp
    have hm : m ≫ epsC V F = m := by
      refine ModuleCat.hom_ext (LinearMap.ext_on hT fun v hv => ?_)
      exact hsupp v F (Finset.subset_biUnion_of_mem supp hv)
    refine ⟨∑ a ∈ F, DirectSum.of (fun c => E ⟶ V c) a (m ≫ projC V a), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ hm
    rw [epsC, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [toAddMonoid_of]
    exact Category.assoc m (projC V a) (Sigma.ι V a)

/-- A compact space is finite-dimensional: the embedding `X ≅ ⨁_{basis} ℚ ↪ ∐ ℚ` is a
finite sum of maps through the summands, so `X` embeds in a finite product of copies of `ℚ`. -/
theorem finite_of_isHomCoproductCompact (E : Q)
    (cpt : IsHomCoproductCompact E) : Module.Finite ℚ E := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ E
  let J := Module.Basis.ofVectorSpaceIndex ℚ E
  let line (_ : J) : Q := ModuleCat.of ℚ ℚ
  let coords : E ≃ₗ[ℚ] ⨁ _ : J, ℚ :=
    B.repr.trans (finsuppLequivDFinsupp ℚ)
  let iso := ModuleCat.coprodIsoDirectSum line
  let emb : E ⟶ ∐ line :=
    ModuleCat.ofHom coords.toLinearMap ≫ iso.inv
  have recover (v : E) : iso.hom.hom (emb.hom v) = coords v :=
    Iso.inv_hom_id_apply iso (coords v)
  have embInj : Function.Injective emb.hom := by
    intro v w hvw
    refine coords.injective ?_
    rw [← recover v, ← recover w, hvw]
  obtain ⟨g, hg⟩ := (cpt J line).2 emb
  -- the components of `emb` are the entries of `g`
  have hcomp (j : J) : emb ≫ projC line j = g j :=
    (congrArg (fun ψ => ψ ≫ projC line j) hg).symm.trans (toAddMonoid_comp_projC line E g j)
  have hproj (j : J) (v : E) : (projC line j).hom (emb.hom v) = (g j).hom v :=
    congrArg (fun ψ => ψ.hom v) (hcomp j)
  let χ : E →ₗ[ℚ] (g.support → ℚ) := LinearMap.pi fun j => (g j).hom
  refine Module.Finite.of_injective χ ((injective_iff_map_eq_zero χ).2 fun v hv => ?_)
  have hz (j : J) : (g j).hom v = 0 := by
    by_cases hj : j ∈ g.support
    · exact congrFun hv ⟨j, hj⟩
    · have hg0 : g j = 0 := by
        by_contra hne
        exact hj (DFinsupp.mem_support_iff.2 hne)
      exact congrArg (fun ψ => ψ.hom v) hg0
  refine embInj (Eq.trans ?_ (map_zero emb.hom).symm)
  obtain ⟨F, hF⟩ := exists_finset_epsC line (emb.hom v)
  refine (hF F (Finset.Subset.refl F)).symm.trans ?_
  rw [epsC, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hp : (projC line j).hom (emb.hom v) = 0 := (hproj j v).trans (hz j)
  show (Sigma.ι line j).hom ((projC line j).hom (emb.hom v)) = 0
  rw [hp, map_zero]

/-- `Shv(pt)^constr = Vect^fd`, the finite-dimensional spaces. -/
def constr : ObjectProperty Q := fun V => Module.Finite ℚ V

/-- `Vect = Ind(Vect^fd)`: coproducts exist, the compact objects are the spaces
isomorphic to finite-dimensional ones, and `ℚ` generates (`Hom(ℚ, X) = X`). -/
theorem isIndCompletion_constr :
    constr.ι.essImage.IsIndCompletion.{0} := by
  refine ⟨fun _ => inferInstance, fun X => ⟨?_, fun hX => ?_⟩, fun X hX => ?_⟩
  · rintro ⟨V, ⟨i⟩⟩
    have : Module.Finite ℚ V.obj := V.property
    let i' : V.obj ≅ X := i
    have : Module.Finite ℚ X := Module.Finite.equiv i'.toLinearEquiv
    exact isHomCoproductCompact_of_finite X
  · exact ⟨⟨X, finite_of_isHomCoproductCompact X hX⟩, ⟨Iso.refl _⟩⟩
  · have fd : constr (ModuleCat.of ℚ ℚ) := inferInstanceAs (Module.Finite ℚ ℚ)
    have unit : constr.ι.essImage (ModuleCat.of ℚ ℚ) := ⟨⟨_, fd⟩, ⟨Iso.refl _⟩⟩
    have hall (x : X) : x = 0 := by
      let probe : ModuleCat.of ℚ ℚ ⟶ X :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
      -- the shift is the identity, so `probe` is itself a map out of `ℚ⟦0⟧`
      have dead : probe = 0 := hX (ModuleCat.of ℚ ℚ) unit 0 probe
      have atOne := congrArg (fun k => k.hom (1 : ℚ)) dead
      simpa [probe] using atOne
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.hom_ext (LinearMap.ext hall)

/-- The renormalization `Shv(pt)^ren = Ind(Shv(pt)^constr) = Vect` of `Shv(pt)^constr = Vect^fd`:
`ins` the inclusion of the finite-dimensional spaces, `un-ren = 𝟭`.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
def pointRenormalization :
    constr.Renormalization.{1} where
  Ren := Q
  ins := constr.ι
  fullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  isIndCompletion :=
    isIndCompletion_constr
  unRen := 𝟭 Q
  commShift :=
    Functor.CommShift.id Q
  isTriangulated :=
    inferInstanceAs (𝟭 Q).IsTriangulated
  preservesCoproducts _ :=
    inferInstanceAs (PreservesColimitsOfShape _ (𝟭 Q))
  insUnRen := Functor.rightUnitor _

section Octahedron

variable {L M N : Q} (s : L ⟶ M) (t : M ⟶ N)

/-- `m₁ : cone u₁₂ → cone u₁₃`, `([y], k) ↦ ([u₂₃ y], k)`. -/
def octM₁ : coneQ s ⟶ coneQ (s ≫ t) :=
  ModuleCat.ofHom (LinearMap.prodMap
    (Submodule.mapQ _ _ t.hom (by
      rintro _ ⟨l, rfl⟩
      exact ⟨l, rfl⟩))
    (Submodule.inclusion (fun l (hl : s.hom l = 0) =>
      show t.hom (s.hom l) = 0 by rw [hl, map_zero])))

/-- `m₃ : cone u₁₃ → cone u₂₃`, `([z], k) ↦ ([z], u₁₂ k)`. -/
def octM₃ : coneQ (s ≫ t) ⟶ coneQ t :=
  ModuleCat.ofHom (LinearMap.prodMap
    (Submodule.mapQ _ _ LinearMap.id
      (by
        rintro _ ⟨l, rfl⟩
        exact ⟨s.hom l, rfl⟩))
    (s.hom.restrict (p := LinearMap.ker (s ≫ t).hom) (q := LinearMap.ker t.hom)
      fun _ hl => hl))

theorem octM₁_apply (m : M) (κ : LinearMap.ker s.hom) :
    (octM₁ s t).hom (Submodule.Quotient.mk m, κ) =
      (Submodule.Quotient.mk (t.hom m), ⟨κ.1, show t.hom (s.hom κ.1) = 0 by
        rw [κ.2, map_zero]⟩) := rfl

theorem octM₃_apply (n : N) (κ : LinearMap.ker (s ≫ t).hom) :
    (octM₃ s t).hom (Submodule.Quotient.mk n, κ) =
      (Submodule.Quotient.mk n, ⟨s.hom κ.1, κ.2⟩) := rfl

/-- The cone triangle is distinguished. -/
theorem coneQ_mem {S T : Q} (k : S ⟶ T) :
    Triangle.mk k (coneQ₂ k) (coneQ₃ k) ∈ distTriang Q :=
  coneQ_exact k

/-- `cone u₁₂ → cone u₁₃ → cone u₂₃ → cone u₁₂` is exact. -/
theorem octahedronCone_exTri :
    ExTri (octM₁ s t) (octM₃ s t) (coneQ₃ t ≫ coneQ₂ s) := by
  refine ⟨?_, ?_, ?_⟩
  · -- exactness at `cone (s ≫ t)`
    intro p
    constructor
    · obtain ⟨cl, κ⟩ := p
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ cl
      rw [Submodule.mkQ_apply, octM₃_apply s t n κ]
      intro h
      have hn : (Submodule.Quotient.mk n : N ⧸ LinearMap.range t.hom) = 0 :=
        congrArg Prod.fst h
      have hκ : s.hom κ.1 = 0 := congrArg (fun q => (q.2 : M)) h
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).1 hn
      refine ⟨(Submodule.Quotient.mk m, ⟨κ.1, hκ⟩), ?_⟩
      rw [octM₁_apply]
      exact Prod.ext (congrArg Submodule.Quotient.mk hm) rfl
    · rintro ⟨⟨cl, κ⟩, rfl⟩
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ cl
      have hκ : s.hom κ.1 = 0 := κ.2
      have hκ' : t.hom (s.hom κ.1) = 0 := by rw [hκ, map_zero]
      refine (octM₃_apply s t (t.hom m) ⟨κ.1, hκ'⟩).trans ?_
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩) (Subtype.ext hκ)
  · -- exactness at `cone t`
    intro p
    constructor
    · obtain ⟨cl, κ⟩ := p
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ cl
      change ((Submodule.Quotient.mk κ.1 : M ⧸ LinearMap.range s.hom),
        (0 : LinearMap.ker s.hom)) = 0 → _
      intro h
      obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (Prod.mk_eq_zero.1 h).1
      have hl' : t.hom (s.hom l) = 0 := by
        rw [hl]
        exact κ.2
      refine ⟨(Submodule.Quotient.mk n, ⟨l, hl'⟩), ?_⟩
      refine (octM₃_apply s t n ⟨l, hl'⟩).trans ?_
      exact Prod.ext rfl (Subtype.ext hl)
    · rintro ⟨⟨cl, κ⟩, rfl⟩
      change ((Submodule.Quotient.mk (s.hom κ.1) : M ⧸ LinearMap.range s.hom),
        (0 : LinearMap.ker s.hom)) = 0
      exact Prod.mk_eq_zero.2 ⟨(Submodule.Quotient.mk_eq_zero _).2 ⟨κ.1, rfl⟩, rfl⟩
  · -- exactness at `cone s`
    intro p
    constructor
    · obtain ⟨cl, κ⟩ := p
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ cl
      rw [Submodule.mkQ_apply, octM₁_apply s t m κ]
      intro h
      have hm : (Submodule.Quotient.mk (t.hom m) : N ⧸ LinearMap.range (s ≫ t).hom) = 0 :=
        congrArg Prod.fst h
      have hκ : κ = 0 := Subtype.ext (congrArg (fun q => (q.2 : L)) h)
      subst hκ
      obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hm
      have inKer : t.hom (m - s.hom l) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hl.symm
      have differ : s.hom (-l) = m - s.hom l - m := by
        rw [map_neg]
        abel
      refine ⟨(0, ⟨m - s.hom l, inKer⟩), ?_⟩
      change ((Submodule.Quotient.mk (m - s.hom l) : M ⧸ LinearMap.range s.hom),
        (0 : LinearMap.ker s.hom)) = _
      exact Prod.ext ((Submodule.Quotient.eq _).2 ⟨-l, differ⟩) rfl
    · rintro ⟨⟨cl, κ⟩, rfl⟩
      have hκ : t.hom κ.1 = 0 := κ.2
      refine (octM₁_apply s t κ.1 0).trans ?_
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨0, ?_⟩) (Subtype.ext rfl)
      exact (map_zero (s ≫ t).hom).trans hκ.symm

/-- The octahedron on the three cone triangles. -/
def octahedronCone :
    Octahedron (u₁₂ := s) (u₂₃ := t) rfl (coneQ_mem s) (coneQ_mem t)
      (coneQ_mem (s ≫ t)) where
  m₁ := octM₁ s t
  m₃ := octM₃ s t
  comm₁ := rfl
  comm₂ := ModuleCat.hom_ext (LinearMap.ext fun p => by
    obtain ⟨cl, κ⟩ := p
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ cl
    rfl)
  comm₃ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext rfl (Subtype.ext (map_zero s.hom)))
  comm₄ := ModuleCat.hom_ext (LinearMap.ext fun p => by
    obtain ⟨cl, κ⟩ := p
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ cl
    rfl)
  mem := octahedronCone_exTri s t

end Octahedron

instance : IsTriangulated Q :=
  IsTriangulated.mk' fun _ _ _ f g =>
    ⟨_, _, _, _, _, _, f, g, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp,
      _, _, coneQ_mem f, _, _, coneQ_mem g, _, _, coneQ_mem (f ≫ g),
      ⟨octahedronCone f g⟩⟩

open _root_.AlgebraicGeometry
open ZeroObject

/-- A t-structure on the `1`-periodic `Vect`: every object is `≤ n`, only `0` is `≥ n`
(on a category with `X⟦1⟧ = X` a t-structure has `≤ 0 = ≤ n` and `≥ 1 = ≥ n` for all `n`). -/
def tStructureQ :
    TStructure Q where
  le _ := ⊤
  ge _ := fun V => IsZero V
  le_isClosedUnderIsomorphisms := fun _ =>
    ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun i hV => hV.of_iso i.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ a _ _ _ hV := (shiftFunctor Q a).map_isZero hV
  zero' _ _ _ _ hV := hV.eq_of_tgt _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one V := ⟨V, 0, trivial, isZero_zero Q, 𝟙 V, 0, 0,
    contractible_distinguished V⟩

/-- `x` lies in the fibre `Y_{𝔽₂} = V(2)` of `Y` over `2` (the section `2` vanishes at
`x`, i.e. `κ(x)` has characteristic `2`). -/
def Marked (S : Scheme.{0}) (s : S) : Prop :=
  s ∉ S.basicOpen (2 : Γ(S, ⊤))

/-- `Y_{𝔽₂}` is closed. -/
theorem isClosed_marked (S : Scheme.{0}) : IsClosed {s : S | Marked S s} := by
  have hopen := (S.basicOpen (2 : Γ(S, ⊤))).isOpen
  exact hopen.isClosed_compl

/-- A morphism maps `U_{𝔽₂}` to `X_{𝔽₂}` and nothing else into it. -/
theorem marked_apply_iff {S T : Scheme.{0}} (g : S ⟶ T) (s : S) :
    Marked T (g s) ↔ Marked S s := by
  have hpre : g ⁻¹ᵁ T.basicOpen (2 : Γ(T, ⊤)) = S.basicOpen (2 : Γ(S, ⊤)) := by
    rw [Scheme.preimage_basicOpen_top,
      map_ofNat]
  unfold Marked
  rw [← hpre]
  exact Iff.rfl

theorem isHomCoproductCompact_rat :
    IsHomCoproductCompact (ModuleCat.of ℚ ℚ : Q) :=
  isHomCoproductCompact_of_finite _

/-- A property of `Vect` that picks out exactly the compact objects presents `Vect` as
its ind-completion (`ℚ` is compact and generates: `Hom(ℚ, X) = X`). -/
theorem isIndCompletion_of_iff (P : ObjectProperty Q)
    (hP : ∀ X, P X ↔ IsHomCoproductCompact X) :
    P.IsIndCompletion.{0} := by
  obtain ⟨_, cpt, _⟩ := isIndCompletion_constr
  have same : P = constr.ι.essImage :=
    funext fun V => propext ((hP V).trans (cpt V).symm)
  rw [same]
  exact isIndCompletion_constr

/-- `Vect^fd` is exactly the compact objects. -/
theorem finite_iff_isHomCoproductCompact (E : Q) :
    Module.Finite ℚ E ↔ IsHomCoproductCompact E :=
  ⟨fun _ => isHomCoproductCompact_of_finite E, finite_of_isHomCoproductCompact E⟩

/-- `F ⊗_ℚ -` commutes with coproducts (it has the right adjoint `Hom(F, -)`). -/
theorem tensorLeft_continuous (E : Q) (I : Type) :
    PreservesColimitsOfShape (Discrete I) (tensorLeft E) := by
  infer_instance

/-- `Vect^fd` is closed under `⊗_ℚ`. -/
theorem constr_tensor {V W : Q} (hV : constr V) (hW : constr W) : constr (V ⊗ W) := by
  have finV : Module.Finite ℚ V := hV
  have finW : Module.Finite ℚ W := hW
  exact (inferInstance : Module.Finite ℚ (TensorProduct ℚ V W))

/-- The unit `ℚ` is finite-dimensional. -/
theorem constr_unit :
    constr (𝟙_ Q) :=
  (inferInstance : Module.Finite ℚ ℚ)

/-- `F ⊗_ℚ -` commutes with the trivial shift `X⟦n⟧ = X`. -/
@[instance_reducible]
def tensorLeftCommShift (E : Q) :
    (tensorLeft E).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext V v
    simp only [NatTrans.comp_app, Iso.trans_hom, Functor.CommShift.isoZero]
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (whiskerLeft_id E V)) v
    exact e.symm
  commShiftIso_add _ _ := by
    ext V v
    simp only [NatTrans.comp_app, Iso.trans_hom, Functor.CommShift.isoAdd',
      Functor.CommShift.isoAdd]
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (whiskerLeft_id E V)) v
    exact e.symm

/-- `F ⊗_ℚ -` is exact (every vector space is flat), so it preserves exact triangles. -/
theorem tensorLeft_isTriangulated (E : Q) :
    letI := tensorLeftCommShift E
    (tensorLeft E).IsTriangulated := by
  let := tensorLeftCommShift E
  have flat {L M N : Q} (a : L ⟶ M) (b : M ⟶ N) (hab : Ex a b) : Ex (E ◁ a) (E ◁ b) :=
    Module.Flat.lTensor_exact E hab
  refine ⟨fun D hD => ?_⟩
  obtain ⟨e₁₂, e₂₃, e₃₁⟩ := hD
  refine ⟨flat _ _ e₁₂, flat _ _ e₂₃, ?_⟩
  show Ex (E ◁ D.mor₃ ≫ 𝟙 _) (E ◁ D.mor₁)
  rw [Category.comp_id]
  exact flat _ _ e₃₁

open Classical in
/-- `ℚ` if `p`, `0` otherwise. -/
def unitOrZero (P : Prop) : Q :=
  if P then 𝟙_ Q else 0

theorem unitOrZero_pos {P : Prop} (hP : P) : unitOrZero P = 𝟙_ Q := by
  unfold unitOrZero
  exact if_pos hP

theorem isZero_unitOrZero_neg {P : Prop} (hP : ¬ P) : IsZero (unitOrZero P) := by
  have e : unitOrZero P = 0 := by
    unfold unitOrZero
    exact if_neg hP
  rw [e]
  exact isZero_zero Q

theorem isZero_tensor_left {V : Q} (hV : IsZero V) (W : Q) : IsZero (V ⊗ W) :=
  Functor.map_isZero (tensorRight W) hV

theorem isZero_tensor_right (V : Q) {W : Q} (hW : IsZero W) : IsZero (V ⊗ W) :=
  Functor.map_isZero (tensorLeft V) hW

/-- `A ⊗ -` depends functorially on `A`. -/
def tensorLeftIso {V W : Q} (i : V ≅ W) : tensorLeft V ≅ tensorLeft W :=
  NatIso.ofComponents (fun E => whiskerRightIso i E) fun a => whisker_exchange _ _

/-- `unitOrZero r ≅ unitOrZero p ⊗ unitOrZero q` when `r ↔ p ∧ q`. -/
def unitOrZeroTensorIso {P₁ P₂ R : Prop} (split : R ↔ P₁ ∧ P₂) :
    unitOrZero R ≅ unitOrZero P₁ ⊗ unitOrZero P₂ := by
  by_cases hR : R
  · rw [unitOrZero_pos hR,
      unitOrZero_pos (split.1 hR).1, unitOrZero_pos (split.1 hR).2]
    exact (λ_ _).symm
  · refine (isZero_unitOrZero_neg hR).iso ?_
    rcases Classical.em P₁ with h₁ | h₁
    · exact isZero_tensor_right _ (isZero_unitOrZero_neg fun h₂ => hR (split.2 ⟨h₁, h₂⟩))
    · exact isZero_tensor_left (isZero_unitOrZero_neg h₁) _

/-- `h : U ⟶ X` sees the fibre over `2`: `U_{𝔽₂} ≠ ∅` whenever `X_{𝔽₂} ≠ ∅`. -/
def Sees {S T : Scheme.{0}} (_g : S ⟶ T) : Prop :=
  (∃ t, Marked T t) → ∃ s, Marked S s

theorem sees_comp_iff {R S T : Scheme.{0}} (g : R ⟶ S) (k : S ⟶ T) :
    Sees (g ≫ k) ↔ Sees g ∧ Sees k := by
  constructor
  · intro both
    refine ⟨?_, fun hT => ?_⟩
    · rintro ⟨s, hs⟩
      exact both ⟨k s, (marked_apply_iff k s).2 hs⟩
    · obtain ⟨r, hr⟩ := both hT
      exact ⟨g r, (marked_apply_iff g r).2 hr⟩
  · rintro ⟨sg, sk⟩ hT
    exact sg (sk hT)

/-- `h^* = unitOrZero (Sees h) ⊗ -`. -/
def pull {S T : Scheme.{0}} (g : S ⟶ T) : Q ⥤ Q :=
  tensorLeft (unitOrZero (Sees g))

/-- `Φ_f = unitOrZero (f vanishes at a point of U_{𝔽₂}) ⊗ -`. -/
def phi {S : Scheme.{0}} (a : Γ(S, ⊤)) : Q ⥤ Q :=
  tensorLeft (unitOrZero (∃ s, Marked S s ∧ s ∉ S.basicOpen a))

instance pull_additive {S T : Scheme.{0}} (g : S ⟶ T) : (pull g).Additive :=
  inferInstanceAs (tensorLeft (unitOrZero (Sees g))).Additive

instance phi_additive {S : Scheme.{0}} (a : Γ(S, ⊤)) : (phi a).Additive :=
  inferInstanceAs
    (tensorLeft (unitOrZero (∃ s, Marked S s ∧ s ∉ S.basicOpen a))).Additive


/-- `Y = Spec ℤ`. -/
abbrev SpecZ : Scheme.{0} :=
  Spec (.of ℤ)

theorem isMaximal_span_two :
    (Ideal.span {(2 : ℤ)}).IsMaximal := by
  have irr : Irreducible (2 : ℤ) := Int.prime_two.irreducible
  exact PrincipalIdealRing.isMaximal_of_irreducible irr

/-- The closed point `y = (2)` of `Spec ℤ`. -/
def pt2 : SpecZ :=
  (⟨Ideal.span {(2 : ℤ)}, isMaximal_span_two.isPrime⟩ : PrimeSpectrum ℤ)

/-- A point of `Spec ℤ` lies over `2` iff its prime contains `2`. -/
theorem marked_specZ_iff (s : SpecZ) :
    Marked SpecZ s ↔ (2 : ℤ) ∈ (s : PrimeSpectrum ℤ).asIdeal := by
  unfold Marked
  rw [basicOpen_eq_of_affine',
    map_ofNat]
  exact Classical.not_not

theorem marked_pt2 :
    Marked SpecZ pt2 :=
  (marked_specZ_iff pt2).2 (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))

/-- `(2)` is the only point of `Spec ℤ` over `2`. -/
theorem eq_pt2_of_marked {s : SpecZ} (hs : Marked SpecZ s) : s = pt2 := by
  have hmem := (marked_specZ_iff s).1 hs
  have hsub : Ideal.span {(2 : ℤ)} ≤ (s : PrimeSpectrum ℤ).asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hmem
  have hideal := isMaximal_span_two.eq_of_le (s : PrimeSpectrum ℤ).isPrime.ne_top hsub
  have e : (s : PrimeSpectrum ℤ).asIdeal = (pt2 : PrimeSpectrum ℤ).asIdeal := hideal.symm
  exact PrimeSpectrum.ext e

/-- `g = 2 ∈ Γ(Spec ℤ, 𝒪)`. -/
def g2 : Γ(SpecZ, ⊤) := 2

theorem isClosed_pt2 :
    IsClosed ({pt2} : Set SpecZ) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    isMaximal_span_two

theorem not_isZero_rat : ¬ IsZero (𝟙_ Q) := by
  intro hzero
  have hsub : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp hzero
  exact one_ne_zero (α := ℚ) (Subsingleton.elim _ _)

theorem unitOrZero_phi_g2 :
    unitOrZero (∃ s, Marked SpecZ s ∧ s ∉ SpecZ.basicOpen g2) = 𝟙_ Q :=
  unitOrZero_pos ⟨_, marked_pt2, marked_pt2⟩

/-- An additive functor preserves binary direct sums. -/
def additiveBiprodIso {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] (A B : C) :
    F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    ext <;> simp [← Functor.map_comp]

section GeneralSplitting

open ComplementaryLemmas
open scoped ZeroObject

variable {k : Type} [Field k] {𝒞 : SheafTheoreticContext.{1, 0, 0} k} (D : 𝒞.TestPairs)
  {Y : Over (Spec (.of k))} {N : Set (CotangentVector Y)}
  (hN : MicrolocalSheafTheory.IsConical N) {g : Γ(Y.left, ⊤)} {y : RationalPoint Y}
  (hyN : MicrolocalSheafTheory.IsIsolatedPoint N g y)
  (hy : IsClosed ({y.image} : Set Y.left))

/-- The canonical splitting `Φ_g(ℚ) ≅ Φ_{g,y}(ℚ) ⊕ Φ_{g,y-disj}(ℚ)` at `y = (2) ∈ Spec ℤ`,
`g = 2`, `N = V(2)`, over `fibreTestPairs`: `Φ_{g,y}(ℚ) = Φ_g(ℚ) = ℚ ⊗ ℚ ≠ 0`, whose restriction
to `Spec ℤ ∖ {(2)}` is zero (that open misses the fibre over `2`), and `Φ_{g,y-disj}(ℚ) = 0` on
`Z = ∅`.
See more: agkrrv-restricted-variation, §H.2.8, formula (H.1).
Catalogue: rt-con-canonical-splitting-vanishing-cycles-isolated-point. -/
def splitting {F : 𝒞.Shv Y} (hF : 𝒞.singSupp F ⊆ N)
    (hs : IsZero ((D.inverseImage (openInclusion ⟨_, hy.isOpen_compl⟩)).obj
      ((D.vanishingCycles g).obj F))) :
    D.VanishingCyclesSplitting hN hyN hy hF where
  atPoint := (D.vanishingCycles g).obj F
  disjoint := 0
  support := ∅
  isClosed_support := isClosed_empty
  notMem_support := Set.notMem_empty _
  iso := isoBiprodZero (isZero_zero _)
  isZero_atPoint := hs
  isZero_disjoint := Functor.map_isZero _ (isZero_zero _)

/-- Non-degeneracy: the summand at `y`, `Φ_{g,y}(ℚ) = ℚ ⊗ ℚ`, is nonzero. -/
theorem not_isZero_splitting_atPoint {F : 𝒞.Shv Y} (hF : 𝒞.singSupp F ⊆ N)
    (hs : IsZero ((D.inverseImage (openInclusion ⟨_, hy.isOpen_compl⟩)).obj
      ((D.vanishingCycles g).obj F))) (h : ¬ IsZero ((D.vanishingCycles g).obj F)) :
    ¬ IsZero (splitting D hN hyN hy hF hs).atPoint :=
  h

/-- The canonical splitting for `F = A ⊕ B` with `Φ_g(A)` supported at `y` and `Φ_g(B)` supported
on a closed `Z` not containing `y`: the summands are `Φ_g(A)` and `Φ_g(B)`.
See more: agkrrv-restricted-variation, §H.2.8, formula (H.1).
Catalogue: rt-con-canonical-splitting-vanishing-cycles-isolated-point. -/
def splittingOfBiprod {A B : 𝒞.Shv Y} (hF : 𝒞.singSupp (A ⊞ B) ⊆ N)
    (hA : IsZero ((D.inverseImage (openInclusion ⟨_, hy.isOpen_compl⟩)).obj
      ((D.vanishingCycles g).obj A)))
    {Z : Set Y.left} (hZ : IsClosed Z) (hyZ : y.image ∉ Z)
    (hB : IsZero ((D.inverseImage (openInclusion ⟨_, hZ.isOpen_compl⟩)).obj
      ((D.vanishingCycles g).obj B))) :
    D.VanishingCyclesSplitting hN hyN hy hF where
  atPoint := (D.vanishingCycles g).obj A
  disjoint := (D.vanishingCycles g).obj B
  support := Z
  isClosed_support := hZ
  notMem_support := hyZ
  iso := additiveBiprodIso (D.vanishingCycles g) A B
  isZero_atPoint := hA
  isZero_disjoint := hB

end GeneralSplitting

/-- Non-degeneracy: `Spec ℤ ∖ {(2)}` is nonempty (`(0)` lies in it), so `{(2)} ≠ Y`. -/
theorem exists_ne_pt2 : ∃ s : SpecZ, s ≠ pt2 := by
  let o : SpecZ := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)
  refine ⟨o, fun same => ?_⟩
  have hm : Marked SpecZ o := by
    rw [same]
    exact marked_pt2
  have two_mem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := (marked_specZ_iff o).1 hm
  exact absurd (Ideal.mem_bot.1 two_mem) two_ne_zero

section TwoStalk

/-- The prime of a stalk: `false ↦ 2`, `true ↦ 3`. -/
def prm : Bool → ℕ
  | false => 2
  | true => 3

/-- Two-stalk sheaves, `Bool → Vect`. -/
abbrev Q2 : Type 1 := Bool → Q

instance : HasShift Q2 ℤ :=
  hasShiftMk Q2 ℤ (trivialShiftCore Q2)

instance : Preadditive Q2 where
  homGroup V W := inferInstanceAs (AddCommGroup (∀ b, V b ⟶ W b))
  add_comp _ _ _ p q r := funext fun b => Preadditive.add_comp _ _ _ (p b) (q b) (r b)
  comp_add _ _ _ p q r := funext fun b => Preadditive.comp_add _ _ _ (p b) (q b) (r b)

instance : HasZeroObject Q2 :=
  inferInstanceAs
    (HasZeroObject (GradedObject Bool Q))

instance (m : ℤ) : (shiftFunctor Q2 m).Additive :=
  inferInstanceAs (𝟭 Q2).Additive

/-- A stalkwise-zero object of `Q2` is zero. -/
theorem isZero_pi {V : Q2} (hV : ∀ b, IsZero (V b)) : IsZero V := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  exact funext fun b => (IsZero.iff_id_eq_zero _).1 (hV b)

/-- The stalks of a zero object of `Q2` are zero. -/
theorem isZero_apply {V : Q2} (hV : IsZero V) (b : Bool) : IsZero (V b) := by
  have hid := (IsZero.iff_id_eq_zero _).1 hV
  exact (IsZero.iff_id_eq_zero _).2 (congrFun hid b)

instance :
    Pretriangulated Q2 where
  distinguishedTriangles := {T | ∀ t, ExTri (T.mor₁ t) (T.mor₂ t) (T.mor₃ t)}
  isomorphic_distinguished T hT T' e t := by
    have iso₁ : IsIso (e.hom.hom₁ t) := inferInstanceAs (IsIso ((Triangle.π₁.mapIso e).hom t))
    have iso₂ : IsIso (e.hom.hom₂ t) := inferInstanceAs (IsIso ((Triangle.π₂.mapIso e).hom t))
    have iso₃ : IsIso (e.hom.hom₃ t) := inferInstanceAs (IsIso ((Triangle.π₃.mapIso e).hom t))
    exact exTri_of_iso (e.hom.hom₁ t) (e.hom.hom₂ t) (e.hom.hom₃ t)
      (congrFun e.hom.comm₁ t) (congrFun e.hom.comm₂ t) (congrFun e.hom.comm₃ t) (hT t)
  contractible_distinguished X t :=
    exTri_contractible (X t) _ (isZero_apply (isZero_zero _) t) _ _
  distinguished_cocone_triangle f :=
    ⟨fun t => coneQ (f t), fun t => coneQ₂ (f t), fun t => coneQ₃ (f t),
      fun t => coneQ_exact (f t)⟩
  rotate_distinguished_triangle T :=
    ⟨fun hT t => (exTri_rotate_iff _ _ _).1 (hT t),
      fun hT t => (exTri_rotate_iff _ _ _).2 (hT t)⟩
  complete_distinguished_triangle_morphism T T' hT hT' a b comm := by
    have stalk (t : Bool) : ∃ c : T.obj₃ t ⟶ T'.obj₃ t,
        T.mor₂ t ≫ c = b t ≫ T'.mor₂ t ∧ T.mor₃ t ≫ a t = c ≫ T'.mor₃ t :=
      fill (a t) (b t) (a t) (b t) (hT t).1 (hT t).2.1 (hT t).2.2 (hT' t).1 (hT' t).2.1
        (hT' t).2.2 (congrFun comm t) (congrFun comm t)
    choose c hc₂ hc₃ using stalk
    exact ⟨c, funext fun t => hc₂ t, funext fun t => hc₃ t⟩

/-- The stalkwise cone `coker f ⊕ ker f`. -/
def coneP {X Y : Q2} (f : X ⟶ Y) : Q2 := fun t => coneQ (f t)

/-- The map `Y → cone f`, stalkwise. -/
def coneP₂ {X Y : Q2} (f : X ⟶ Y) : Y ⟶ coneP f := fun t => coneQ₂ (f t)

/-- The map `cone f → X`, stalkwise. -/
def coneP₃ {X Y : Q2} (f : X ⟶ Y) : coneP f ⟶ X := fun t => coneQ₃ (f t)

/-- The stalkwise cone triangle is distinguished. -/
theorem coneP_mem {V W : Q2} (p : V ⟶ W) :
    Triangle.mk p (coneP₂ p) (coneP₃ p) ∈ distTriang Q2 := by
  intro b
  exact coneQ_exact (p b)

/-- The octahedron on three stalkwise cone triangles, stalk by stalk. -/
def octahedronConeP {V₁ V₂ V₃ : Q2} (p : V₁ ⟶ V₂) (q : V₂ ⟶ V₃) :
    Octahedron (u₁₂ := p) (u₂₃ := q) rfl
      (coneP_mem p) (coneP_mem q) (coneP_mem (p ≫ q)) where
  m₁ b := octM₁ (p b) (q b)
  m₃ b := octM₃ (p b) (q b)
  comm₁ := funext fun b => (octahedronCone (p b) (q b)).comm₁
  comm₂ := funext fun b => (octahedronCone (p b) (q b)).comm₂
  comm₃ := funext fun b => (octahedronCone (p b) (q b)).comm₃
  comm₄ := funext fun b => (octahedronCone (p b) (q b)).comm₄
  mem b := octahedronCone_exTri (p b) (q b)

instance : IsTriangulated Q2 :=
  IsTriangulated.mk' (by
    intro _ _ _ v w
    exact ⟨_, _, _, _, _, _, v, w, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp,
      _, _, coneP_mem v, _, _, coneP_mem w, _, _, coneP_mem (v ≫ w),
      ⟨octahedronConeP v w⟩⟩)

/-- The t-structure on `Q2` with every object `≤ n` and only `0` `≥ n`. -/
def tStructureP :
    TStructure Q2 where
  le _ := ⊤
  ge _ := fun F => IsZero F
  le_isClosedUnderIsomorphisms := fun _ =>
    ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun e hF => hF.of_iso e.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ a _ _ _ hF := (shiftFunctor Q2 a).map_isZero hF
  zero' _ _ _ _ hG := hG.eq_of_tgt _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one F := ⟨F, _, trivial, isZero_zero Q2, 𝟙 F, _, _,
    contractible_distinguished F⟩

/-- The stalk at `i` of a triangle of `Q2`. -/
abbrev stalkTri (D : Triangle Q2) (b : Bool) : Triangle Q :=
  Triangle.mk (D.mor₁ b) (D.mor₂ b) (D.mor₃ b)

/-- `τ^{≥n} F = 0`. -/
theorem isZero_truncGE (F : Q2) (n : ℤ) : IsZero ((tStructureP.truncGE n).obj F) := by
  have hge := tStructureP.isGE_truncGE_obj F n n
  exact hge.ge

/-- A zero stalk of `F` is a zero stalk of `τ^{≤n} F`. -/
theorem isZero_truncLE_apply (V : Q2) (m : ℤ) (b : Bool) (hV : IsZero (V b)) :
    IsZero ((tStructureP.truncLE m).obj V b) := by
  have hz := isZero_apply (isZero_truncGE V (m + 1)) b
  exact Triangle.isZero₁_of_isZero₂₃
    (stalkTri ((tStructureP.triangleLEGE m (m + 1) rfl).obj V) b)
    (tStructureP.triangleLEGE_distinguished m (m + 1) rfl V b) hV hz

/-- `x` lies in the fibre `Y_{𝔽_p} = V(p)` of `Y` over `p`. -/
def MarkedP (q : ℕ) (S : Scheme.{0}) (s : S) : Prop :=
  s ∉ S.basicOpen (q : Γ(S, ⊤))

/-- `Y_{𝔽_p}` is closed. -/
theorem isClosed_markedP (p : ℕ) (Y : Scheme.{0}) : IsClosed {x : Y | MarkedP p Y x} := by
  have hc := (Y.basicOpen (p : Γ(Y, ⊤))).isOpen.isClosed_compl
  exact hc

/-- A morphism maps `U_{𝔽_p}` to `X_{𝔽_p}` and nothing else into it. -/
theorem markedP_apply_iff (q : ℕ) {S T : Scheme.{0}} (g : S ⟶ T) (s : S) :
    MarkedP q T (g s) ↔ MarkedP q S s := by
  have hpre : g ⁻¹ᵁ T.basicOpen (q : Γ(T, ⊤)) = S.basicOpen (q : Γ(S, ⊤)) := by
    rw [Scheme.preimage_basicOpen_top,
      map_natCast]
  unfold MarkedP
  rw [← hpre]
  exact Iff.rfl


end TwoStalk

end
  RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Characteristic
