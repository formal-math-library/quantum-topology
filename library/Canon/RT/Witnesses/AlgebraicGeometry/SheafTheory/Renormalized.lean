import Canon.AlgebraicGeometry.SheafTheory.Renormalized
import Canon.AlgebraicGeometry.SheafTheory.Renormalized.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic

universe u

open CategoryTheory
open MonoidalCategory Limits
open Pretriangulated Triangulated
open DirectSum

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.SheafTheory.Renormalized

/-- Rational vector spaces, as a category. -/
abbrev Q : Type 1 :=
  ModuleCat.{0} ℚ

/-- The `ℤ`-shift all of whose functors are the identity. -/
def trivialShiftCore (D : Type*) [Category D] :
    ShiftMkCore D ℤ where
  F _ := 𝟭 D
  zero := Iso.refl _
  add _ _ := Iso.refl _

instance : HasShift Q ℤ :=
  hasShiftMk Q ℤ (trivialShiftCore Q)

instance (k : ℤ) :
    (shiftFunctor Q k).Additive :=
  inferInstanceAs (𝟭 Q).Additive

/-- Exactness of `U → V → W` at the middle term. -/
def Ex {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) : Prop :=
  Function.Exact p.hom q.hom

/-- A sequence isomorphic to an exact one is exact. -/
theorem ex_of_iso {U V W U' V' W' : Q}
    {p : U ⟶ V} {q : V ⟶ W} {p' : U' ⟶ V'} {q' : V' ⟶ W'}
    (eu : U ⟶ U') (ev : V ⟶ V') (ew : W ⟶ W')
    [IsIso eu] [IsIso ev] [IsIso ew]
    (s₁ : p ≫ ev = eu ≫ p') (s₂ : q ≫ ew = ev ≫ q')
    (H : Ex p' q') : Ex p q := by
  -- commutativity, elementwise
  have left (u : U) : ev.hom (p.hom u) = p'.hom (eu.hom u) :=
    congrArg (fun m => m.hom u) s₁
  have right (v : V) : ew.hom (q.hom v) = q'.hom (ev.hom v) :=
    congrArg (fun m => m.hom v) s₂
  -- the inverses, elementwise
  have ru (u' : U') : eu.hom ((inv eu).hom u') = u' :=
    congrArg (fun m => m.hom u') (IsIso.inv_hom_id eu)
  have lv (v : V) : (inv ev).hom (ev.hom v) = v :=
    congrArg (fun m => m.hom v) (IsIso.hom_inv_id ev)
  have lw (w : W) : (inv ew).hom (ew.hom w) = w :=
    congrArg (fun m => m.hom w) (IsIso.hom_inv_id ew)
  have jv (v v₀ : V) (e : ev.hom v = ev.hom v₀) : v = v₀ :=
    calc
      v = (inv ev).hom (ev.hom v) := (lv v).symm
      _ = (inv ev).hom (ev.hom v₀) := by rw [e]
      _ = v₀ := lv v₀
  have jw (w w₀ : W) (e : ew.hom w = ew.hom w₀) : w = w₀ :=
    calc
      w = (inv ew).hom (ew.hom w) := (lw w).symm
      _ = (inv ew).hom (ew.hom w₀) := by rw [e]
      _ = w₀ := lw w₀
  intro v
  constructor
  · intro hv
    have hv' : q'.hom (ev.hom v) = 0 := by rw [← right, hv, map_zero]
    obtain ⟨u', hu'⟩ := (H (ev.hom v)).1 hv'
    exact ⟨(inv eu).hom u', jv _ _ (by rw [left, ru, hu'])⟩
  · rintro ⟨u, rfl⟩
    have hw : ew.hom (q.hom (p.hom u)) = 0 := by
      rw [right, left]
      exact (H _).2 ⟨_, rfl⟩
    exact jw _ _ (hw.trans (map_zero ew.hom).symm)

/-- Exactness is insensitive to the sign of the first map. -/
theorem ex_neg_left {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex (-p) q ↔ Ex p q := by
  have same : Set.range (-p).hom = Set.range p.hom := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨-u, by rw [map_neg]; rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨-u, ?_⟩
      show -(p.hom (-u)) = p.hom u
      rw [map_neg, neg_neg]
  refine forall_congr' fun v => ?_
  rw [same]

/-- Exactness is insensitive to the sign of the second map. -/
theorem ex_neg_right {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex p (-q) ↔ Ex p q := by
  have same (v : V) : (-q).hom v = 0 ↔ q.hom v = 0 := by
    show -(q.hom v) = 0 ↔ _
    exact neg_eq_zero
  exact forall_congr' fun v => by exact iff_congr (same v) Iff.rfl

/-- A cone for `p : U → V`, namely `coker p ⊕ ker p`. -/
def coneQ {U V : Q} (p : U ⟶ V) : Q :=
  ModuleCat.of ℚ
    ((V ⧸ LinearMap.range p.hom) × LinearMap.ker p.hom)

/-- The map from `V` into the cone, landing in the cokernel. -/
def coneQ₂ {U V : Q} (p : U ⟶ V) : V ⟶ coneQ p :=
  ModuleCat.ofHom
    (LinearMap.prod (LinearMap.range p.hom).mkQ 0)

/-- The map from the cone back to `U`, which only sees the kernel. -/
def coneQ₃ {U V : Q} (p : U ⟶ V) : coneQ p ⟶ U :=
  ModuleCat.ofHom
    ((LinearMap.ker p.hom).subtype ∘ₗ LinearMap.snd _ _ _)

/-- The sequence `U → V → coker p ⊕ ker p → U → V` is exact at its three inner terms. -/
theorem coneQ_exact {U V : Q} (p : U ⟶ V) :
    Ex p (coneQ₂ p) ∧
      Ex (coneQ₂ p) (coneQ₃ p) ∧
      Ex (coneQ₃ p) p := by
  refine ⟨fun v => ?_, fun w => ?_, fun u => ?_⟩
  · change ((Submodule.Quotient.mk v : V ⧸ LinearMap.range p.hom),
      (0 : LinearMap.ker p.hom)) = 0 ↔ v ∈ Set.range p.hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hv => LinearMap.mem_range.1 hv.1, fun hv => ⟨LinearMap.mem_range.2 hv, rfl⟩⟩
  · change ((w.2 : U) = 0 ↔ _)
    refine ⟨fun hw => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ w.1
      exact ⟨v, Prod.ext hv (Subtype.ext hw.symm)⟩
    · rintro ⟨v, rfl⟩
      rfl
  · refine ⟨fun hu => ⟨(0, ⟨u, hu⟩), rfl⟩, ?_⟩
    rintro ⟨w, rfl⟩
    exact w.2.2

/-- Axiom (TR3), one vertex at a time: between two exact rows, the missing vertical map is built
on `range q` and on a complement of that subspace. -/
theorem fill {A B C A₁ B₁ A' B' C' A₁' B₁' : Q}
    {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ A₁} {p₁ : A₁ ⟶ B₁}
    {p' : A' ⟶ B'} {q' : B' ⟶ C'} {r' : C' ⟶ A₁'} {p₁' : A₁' ⟶ B₁'}
    (u : A ⟶ A') (v : B ⟶ B') (u₁ : A₁ ⟶ A₁') (v₁ : B₁ ⟶ B₁')
    (xB : Ex p q) (xC : Ex q r) (xA : Ex r p₁)
    (xB' : Ex p' q') (xC' : Ex q' r') (xA' : Ex r' p₁')
    (sL : p ≫ v = u ≫ p') (sR : p₁ ≫ v₁ = u₁ ≫ p₁') :
    ∃ k : C ⟶ C', q ≫ k = v ≫ q' ∧ r ≫ u₁ = k ≫ r' := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range q.hom)
  -- elements with equal image under `q` have equal image under `q' ∘ v`
  have dep (b b₀ : B) (e : q.hom b = q.hom b₀) : q'.hom (v.hom b) = q'.hom (v.hom b₀) := by
    obtain ⟨a, ha⟩ := (xB (b - b₀)).1 (by rw [map_sub, e, sub_self])
    have sq : v.hom (p.hom a) = p'.hom (u.hom a) :=
      congrArg (fun m => m.hom a) sL
    have vanish : q'.hom (v.hom (b - b₀)) = 0 := by
      rw [← ha, sq]
      exact (xB' _).2 ⟨_, rfl⟩
    rwa [map_sub, map_sub, sub_eq_zero] at vanish
  -- first piece: on `range q`, through a linear section of `q`
  obtain ⟨j₁, hj₁⟩ := LinearMap.exists_rightInverse_of_surjective q.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let k₁ : LinearMap.range q.hom →ₗ[ℚ] C' := q'.hom ∘ₗ v.hom ∘ₗ j₁
  have hk₁ (b : B) : k₁ ⟨q.hom b, ⟨b, rfl⟩⟩ = q'.hom (v.hom b) := by
    have e := congrArg Subtype.val (LinearMap.congr_fun hj₁ ⟨q.hom b, ⟨b, rfl⟩⟩)
    exact dep (j₁ ⟨q.hom b, ⟨b, rfl⟩⟩) b e
  -- second piece: on the complement, through a linear section of `r'`
  have lands (x : K) : u₁.hom (r.hom x) ∈ LinearMap.range r'.hom := by
    have sq : v₁.hom (p₁.hom (r.hom x)) = p₁'.hom (u₁.hom (r.hom x)) :=
      congrArg (fun m => m.hom (r.hom x)) sR
    have vanish : p₁.hom (r.hom x) = 0 := (xA _).2 ⟨_, rfl⟩
    refine (xA' _).1 ?_
    rw [← sq, vanish, map_zero]
  obtain ⟨j₂, hj₂⟩ := LinearMap.exists_rightInverse_of_surjective r'.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let k₂ : K →ₗ[ℚ] C' := j₂ ∘ₗ (u₁.hom ∘ₗ r.hom ∘ₗ K.subtype).codRestrict _ lands
  have hk₂ (x : K) : r'.hom (k₂ x) = u₁.hom (r.hom x) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hj₂ ⟨u₁.hom (r.hom x), lands x⟩)
  -- the two pieces together, and the squares they fill
  let k := LinearMap.ofIsCompl hK k₁ k₂
  have onRange (b : B) : k (q.hom b) = q'.hom (v.hom b) := by
    rw [← hk₁ b]
    exact LinearMap.ofIsCompl_apply_left hK ⟨q.hom b, ⟨b, rfl⟩⟩
  have onCompl (x : C) (hx : x ∈ K) : r'.hom (k x) = u₁.hom (r.hom x) := by
    have e : k x = k₂ ⟨x, hx⟩ := LinearMap.ofIsCompl_apply_right hK ⟨x, hx⟩
    rw [e]
    exact hk₂ ⟨x, hx⟩
  have total (z : C) : u₁.hom (r.hom z) = r'.hom (k z) := by
    have hz : z ∈ LinearMap.range q.hom ⊔ K := by
      rw [hK.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨b, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 hz
    have n₁ : r.hom (q.hom b) = 0 := (xC _).2 ⟨_, rfl⟩
    have n₂ : r'.hom (q'.hom (v.hom b)) = 0 := (xC' _).2 ⟨_, rfl⟩
    rw [map_add r.hom, map_add u₁.hom, map_add k, map_add r'.hom, onCompl x hx, onRange, n₁, n₂,
      map_zero]
  exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext (LinearMap.ext fun b => onRange b),
    ModuleCat.hom_ext (LinearMap.ext fun z => total z)⟩

/-- Exactness of the triangle `U → V → W → U` at all three vertices. -/
def ExTri {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) (r : W ⟶ U) : Prop :=
  Ex p q ∧ Ex q r ∧ Ex r p

/-- A triangle isomorphic to an exact one is exact. -/
theorem exTri_of_iso {U V W U' V' W' : Q}
    {p : U ⟶ V} {q : V ⟶ W} {r : W ⟶ U}
    {p' : U' ⟶ V'} {q' : V' ⟶ W'} {r' : W' ⟶ U'}
    (eu : U ⟶ U') (ev : V ⟶ V') (ew : W ⟶ W')
    [IsIso eu] [IsIso ev] [IsIso ew]
    (s₁ : p ≫ ev = eu ≫ p') (s₂ : q ≫ ew = ev ≫ q') (s₃ : r ≫ eu = ew ≫ r')
    (H : ExTri p' q' r') : ExTri p q r :=
  ⟨ex_of_iso eu ev ew s₁ s₂ H.1,
    ex_of_iso ev ew eu s₂ s₃ H.2.1,
    ex_of_iso ew eu ev s₃ s₁ H.2.2⟩

/-- An identity map completed by a zero object gives an exact triangle. -/
theorem exTri_contractible (V N : Q) (hN : IsZero N)
    (q : V ⟶ N) (r : N ⟶ V) : ExTri (𝟙 V) q r := by
  have triv (n : N) : n = 0 :=
    congrArg (fun m => m.hom n) (hN.eq_of_src (𝟙 N) 0)
  have rz (n : N) : r.hom n = 0 := by
    rw [triv n]
    exact map_zero r.hom
  refine ⟨fun v => ?_, fun n => ?_, fun v => ?_⟩
  · exact ⟨fun _ => ⟨v, rfl⟩, fun _ => triv _⟩
  · exact ⟨fun _ => ⟨0, (triv _).trans (triv _).symm⟩, fun _ => rz n⟩
  · refine ⟨fun hv => ⟨0, ?_⟩, ?_⟩
    · rw [map_zero]
      exact hv.symm
    · rintro ⟨n, rfl⟩
      exact rz n

/-- Rotating a triangle neither creates nor destroys exactness. -/
theorem exTri_rotate_iff {U V W : Q}
    (p : U ⟶ V) (q : V ⟶ W) (r : W ⟶ U) :
    ExTri p q r ↔ ExTri q r (-p) :=
  ⟨fun H => ⟨H.2.1, ex_neg_right.2 H.2.2, ex_neg_left.2 H.1⟩,
    fun H => ⟨ex_neg_left.1 H.2.2, H.1, ex_neg_right.1 H.2.1⟩⟩

instance : Pretriangulated Q where
  distinguishedTriangles := {D | ExTri D.mor₁ D.mor₂ D.mor₃}
  isomorphic_distinguished D hD D' i := by
    have j₁ : IsIso i.hom.hom₁ := inferInstanceAs (IsIso (Triangle.π₁.mapIso i).hom)
    have j₂ : IsIso i.hom.hom₂ := inferInstanceAs (IsIso (Triangle.π₂.mapIso i).hom)
    have j₃ : IsIso i.hom.hom₃ := inferInstanceAs (IsIso (Triangle.π₃.mapIso i).hom)
    exact exTri_of_iso i.hom.hom₁ i.hom.hom₂ i.hom.hom₃ i.hom.comm₁ i.hom.comm₂ i.hom.comm₃ hD
  contractible_distinguished V := exTri_contractible V _ (isZero_zero Q) _ _
  distinguished_cocone_triangle p := ⟨coneQ p, coneQ₂ p, coneQ₃ p, coneQ_exact p⟩
  rotate_distinguished_triangle D := exTri_rotate_iff D.mor₁ D.mor₂ D.mor₃
  complete_distinguished_triangle_morphism D D' hD hD' u v s :=
    fill u v u v hD.1 hD.2.1 hD.2.2 hD'.1 hD'.2.1 hD'.2.2 s s

section Compact

variable {J : Type}
variable (V : J → Q) [HasCoproduct V]

/-- The projection of `∐ V` to its `k`-th summand, zero on all the other summands. -/
def projC [DecidableEq J] (k : J) : ∐ V ⟶ V k :=
  Sigma.desc fun a =>
    if e : a = k then eqToHom (congrArg V e) else 0

/-- What `projC` does on a single summand. -/
theorem ι_projC [DecidableEq J] (a k : J) :
    Sigma.ι V a ≫ projC V k =
      if e : a = k then eqToHom (congrArg V e) else 0 := by
  unfold projC
  rw [Sigma.ι_desc]

/-- The `k`-th projection of `∑ wₐ ≫ ιₐ` is `w k`. -/
theorem toAddMonoid_comp_projC [DecidableEq J] (U : Q)
    (w : ⨁ a, (U ⟶ V a)) (k : J) :
    (toAddMonoid fun a => Preadditive.rightComp U (Sigma.ι V a)) w ≫
      projC V k = w k := by
  induction w using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, Limits.zero_comp]
  | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy, DirectSum.add_apply]
  | of a m =>
    rw [toAddMonoid_of]
    change (m ≫ Sigma.ι V a) ≫ projC V k = _
    rw [Category.assoc, ι_projC]
    by_cases hak : a = k
    · subst hak
      rw [dif_pos rfl, DirectSum.of_eq_same, eqToHom_refl, Category.comp_id]
    · rw [dif_neg hak, Limits.comp_zero]
      exact (DirectSum.of_eq_of_ne (β := fun b => U ⟶ V b) a k m (Ne.symm hak)).symm

/-- The endomorphism of `∐ V` that keeps the summands indexed by `S` and kills the
rest. -/
def epsC [DecidableEq J] (S : Finset J) : ∐ V ⟶ ∐ V :=
  ∑ a ∈ S, projC V a ≫ Sigma.ι V a

/-- Summands indexed by `S` are fixed by `epsC S`. -/
theorem ι_epsC [DecidableEq J] {S : Finset J} {k : J}
    (hk : k ∈ S) : Sigma.ι V k ≫ epsC V S = Sigma.ι V k := by
  rw [epsC, Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [← Category.assoc, ι_projC, dif_pos rfl]
    rw [eqToHom_refl, Category.id_comp]
  · intro a _ ha
    rw [← Category.assoc, ι_projC, dif_neg (Ne.symm ha), Limits.zero_comp]
  · exact fun hk' => absurd hk hk'

/-- The span of the summands inside `∐ V`. -/
def spanC : Submodule ℚ (∐ V : Q) :=
  ⨆ a, LinearMap.range (Sigma.ι V a).hom

/-- The summands span the coproduct, because the quotient by their span receives the zero
map from each of them. -/
theorem spanC_eq_top : spanC V = ⊤ := by
  let r : ∐ V ⟶ ModuleCat.of ℚ ((∐ V : Q) ⧸ spanC V) :=
    ModuleCat.ofHom (spanC V).mkQ
  have hr : r = 0 := by
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [Limits.comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (spanC V).mkQ ((Sigma.ι V a).hom v) = 0
    have hv : (Sigma.ι V a).hom v ∈ LinearMap.ker (spanC V).mkQ := by
      rw [Submodule.ker_mkQ]
      exact Submodule.mem_iSup_of_mem a (LinearMap.mem_range_self _ v)
    exact LinearMap.mem_ker.1 hv
  have hm : (spanC V).mkQ = 0 := by
    have e := congrArg (fun m => m.hom) hr
    exact e
  exact (Submodule.ker_mkQ (spanC V)).symm.trans (LinearMap.ker_eq_top.2 hm)

/-- An element of a coproduct is fixed by `epsC S` as soon as the finite set `S` is large
enough. -/
theorem exists_finset_epsC [DecidableEq J] (v : (∐ V : Q)) :
    ∃ S₀ : Finset J, ∀ S, S₀ ⊆ S → (epsC V S).hom v = v := by
  have hv : v ∈ spanC V := by
    rw [spanC_eq_top]
    exact Submodule.mem_top
  obtain ⟨S₀, hS₀⟩ := Submodule.mem_iSup_iff_exists_finset.1 hv
  refine ⟨S₀, fun S hS => ?_⟩
  have fixed (x : (∐ V : Q)) :
      x ∈ LinearMap.ker ((epsC V S).hom - LinearMap.id) ↔ (epsC V S).hom x = x := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero
  have below : (⨆ a ∈ S₀, LinearMap.range (Sigma.ι V a).hom) ≤
      LinearMap.ker ((epsC V S).hom - LinearMap.id) := by
    refine iSup₂_le fun a ha => ?_
    rintro _ ⟨x, rfl⟩
    refine (fixed _).2 ?_
    exact congrArg (fun m => m.hom x) (ι_epsC V (hS ha))
  exact (fixed v).1 (below hS₀)

end Compact

/-- A finite-dimensional space is compact, because each map from it to a coproduct only
meets finitely many summands. -/
theorem isHomCoproductCompact_of_finite (U : Q) [Module.Finite ℚ U] :
    IsHomCoproductCompact U := by
  intro J _ V _
  refine ⟨fun w w' e => DFinsupp.ext fun k => ?_, fun p => ?_⟩
  · rw [← toAddMonoid_comp_projC V U w k, e, toAddMonoid_comp_projC]
  · obtain ⟨B, hB⟩ := (inferInstance : Module.Finite ℚ U).fg_top
    choose G hG using fun b : U => exists_finset_epsC V (p.hom b)
    let S := B.biUnion G
    have hp : p ≫ epsC V S = p := by
      refine ModuleCat.hom_ext (LinearMap.ext_on hB fun b hb => ?_)
      exact hG b S (Finset.subset_biUnion_of_mem G hb)
    have expand := hp
    rw [epsC, Preadditive.comp_sum] at expand
    refine ⟨∑ a ∈ S, DirectSum.of (fun b => U ⟶ V b) a (p ≫ projC V a), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans expand
    rw [toAddMonoid_of]
    exact Category.assoc p (projC V a) (Sigma.ι V a)

/-- Compact objects of `Vect` are finite-dimensional. A basis identifies `U` with a direct
sum of copies of `ℚ`, hence embeds it in `∐ ℚ`; by compactness this embedding only involves
finitely many summands, and their coordinates embed `U` in a finite power of `ℚ`. -/
theorem finite_of_isHomCoproductCompact
    (U : Q) (hU : IsHomCoproductCompact U) : Module.Finite ℚ U := by
  classical
  let J := Module.Basis.ofVectorSpaceIndex ℚ U
  let L : J → Q := fun _ =>
    ModuleCat.of ℚ ℚ
  let c : U ≃ₗ[ℚ] ⨁ _ : J, ℚ :=
    (Module.Basis.ofVectorSpace ℚ U).repr.trans (finsuppLequivDFinsupp ℚ)
  let p : U ⟶ ∐ L :=
    ModuleCat.ofHom c.toLinearMap ≫ (ModuleCat.coprodIsoDirectSum L).inv
  have readOff (u : U) : (ModuleCat.coprodIsoDirectSum L).hom.hom (p.hom u) = c u :=
    Iso.inv_hom_id_apply (ModuleCat.coprodIsoDirectSum L) (c u)
  have p_inj : Function.Injective p.hom := by
    intro u u' e
    apply c.injective
    rw [← readOff, ← readOff, e]
  obtain ⟨w, hw⟩ := (hU J L).2 p
  have asSum : (toAddMonoid fun a => Preadditive.rightComp U (Sigma.ι L a) :
      (⨁ a, (U ⟶ L a)) →+ _) w = ∑ a ∈ w.support, w a ≫ Sigma.ι L a := by
    show DFinsupp.sumAddHom _ w = _
    rw [DFinsupp.sumAddHom_apply]
    rfl
  have p_eq : ∀ u : U, p.hom u = ∑ a ∈ w.support, (Sigma.ι L a).hom ((w a).hom u) := by
    intro u
    rw [← hw, asSum, ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  -- the finitely many coordinates that matter
  let m : U →ₗ[ℚ] (w.support → ℚ) := LinearMap.pi fun a => (w a).hom
  have m_inj : Function.Injective m := by
    intro u u' e
    apply p_inj
    rw [p_eq, p_eq]
    exact Finset.sum_congr rfl fun a ha =>
      congrArg (Sigma.ι L a).hom (congrFun e ⟨a, ha⟩)
  exact Module.Finite.of_injective m m_inj

/-- The constructible objects over the point, `Shv(pt)^constr = Vect^fd`: the vector
spaces of finite dimension. -/
def constr : ObjectProperty Q := fun V => Module.Finite ℚ V

/-- `Vect` is `Ind(Vect^fd)`. It has coproducts, its compact objects are those isomorphic
to a finite-dimensional space, and `ℚ` is a generator because `Hom(ℚ, V) = V`. -/
theorem isIndCompletion_constr :
    ObjectProperty.IsIndCompletion.{0} constr.ι.essImage := by
  refine ⟨fun _ => inferInstance, fun V => ⟨?_, fun hV => ⟨⟨V, ?_⟩, ⟨Iso.refl _⟩⟩⟩, ?_⟩
  · rintro ⟨U, ⟨i⟩⟩
    have : Module.Finite ℚ U.obj := U.property
    have hU := isHomCoproductCompact_of_finite U.obj
    exact SingularSupportBettiDualitySanity.isHomCoproductCompact_of_iso i hU
  · exact finite_of_isHomCoproductCompact V hV
  · intro V hV
    have line : constr (ModuleCat.of ℚ ℚ) := inferInstanceAs (Module.Finite ℚ ℚ)
    have gen : constr.ι.essImage (ModuleCat.of ℚ ℚ) := ⟨⟨_, line⟩, ⟨Iso.refl _⟩⟩
    rw [IsZero.iff_id_eq_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    let t : ModuleCat.of ℚ ℚ ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V x)
    have killed := hV _ gen 0 (((shiftFunctorZero Q ℤ).app _).hom ≫ t)
    have ht : t = 0 := by
      rw [← Iso.inv_hom_id_assoc ((shiftFunctorZero Q ℤ).app _) t, killed, comp_zero]
    have value := congrArg (fun m => m.hom (1 : ℚ)) ht
    simpa [t] using value

/-- The renormalized category over the point: `Shv(pt)^constr = Vect^fd` has
`Shv(pt)^ren = Ind(Shv(pt)^constr) = Vect`. Here `ins` is the inclusion of `Vect^fd` in `Vect`
and `un-ren` is the identity functor.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
def pointRenormalization :
    constr.Renormalization.{1, 0} :=
  { Ren := Q, ins := constr.ι,
    fullyFaithful := Functor.FullyFaithful.ofFullyFaithful _,
    isIndCompletion := isIndCompletion_constr, unRen := 𝟭 Q,
    commShift := Functor.CommShift.id Q, isTriangulated := inferInstanceAs (𝟭 Q).IsTriangulated,
    preservesCoproducts := fun _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 Q)),
    insUnRen := Functor.rightUnitor _ }

section Octahedron

variable {A B C : Q}
variable (f : A ⟶ B) (g : B ⟶ C)

/-- The first map of the octahedron, `m₁ : cone f → cone (f ≫ g)`, sending `([b], x)` to
`([g b], x)`. -/
def octM₁ :
    coneQ f ⟶ coneQ (f ≫ g) :=
  ModuleCat.ofHom (LinearMap.prodMap
    (Submodule.mapQ _ _ g.hom (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩))
    (Submodule.inclusion (fun x (hx : f.hom x = 0) =>
      show g.hom (f.hom x) = 0 by rw [hx, map_zero])))

/-- The second map of the octahedron, `m₃ : cone (f ≫ g) → cone g`, sending `([c], x)` to
`([c], f x)`. -/
def octM₃ :
    coneQ (f ≫ g) ⟶ coneQ g :=
  ModuleCat.ofHom (LinearMap.prodMap
    (Submodule.mapQ _ _
      LinearMap.id (by
        rintro _ ⟨x, rfl⟩
        exact ⟨f.hom x, rfl⟩))
    (f.hom.restrict
      (p := LinearMap.ker (f ≫ g).hom) (q := LinearMap.ker g.hom) fun _ hx => hx))

theorem octM₁_apply (b : B) (x : LinearMap.ker f.hom) :
    (octM₁ f g).hom (Submodule.Quotient.mk b, x) =
      (Submodule.Quotient.mk (g.hom b),
        ⟨x.1, show g.hom (f.hom x.1) = 0 by rw [x.2, map_zero]⟩) := rfl

theorem octM₃_apply (c : C) (x : LinearMap.ker (f ≫ g).hom) :
    (octM₃ f g).hom (Submodule.Quotient.mk c, x) =
      (Submodule.Quotient.mk c, ⟨f.hom x.1, x.2⟩) := rfl

/-- `U → V → cone p → U` is a distinguished triangle. -/
theorem coneQ_mem {U V : Q} (p : U ⟶ V) :
    Triangle.mk p (coneQ₂ p) (coneQ₃ p) ∈ distTriang Q :=
  coneQ_exact p

/-- The three cones form an exact triangle
`cone f → cone (f ≫ g) → cone g → cone f`. -/
theorem octahedronCone_exTri :
    ExTri (octM₁ f g) (octM₃ f g) (coneQ₃ g ≫ coneQ₂ f) := by
  refine ⟨?_, ?_, ?_⟩
  -- the cone of the composite
  · rintro ⟨t, x⟩
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ t
    rw [Submodule.mkQ_apply, octM₃_apply f g]
    constructor
    · intro e
      have hc : (Submodule.Quotient.mk c : C ⧸ LinearMap.range g.hom) = 0 :=
        congrArg Prod.fst e
      have hx : f.hom x.1 = 0 := congrArg (fun s => (s.2 : B)) e
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
      refine ⟨(Submodule.Quotient.mk b, ⟨x.1, hx⟩), ?_⟩
      rw [octM₁_apply]
      exact Prod.ext (congrArg Submodule.Quotient.mk hb) rfl
    · rintro ⟨⟨s, y⟩, e⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ s
      rw [Submodule.mkQ_apply, octM₁_apply f g] at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨a, ha⟩ := (Submodule.Quotient.eq _).1 e₁
      have ha' : g.hom (f.hom a) = g.hom b - c := ha
      have hy : (y : A) = x := congrArg Subtype.val e₂
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨b - f.hom a, ?_⟩) (Subtype.ext ?_)
      · rw [map_sub, ha']
        abel
      · show f.hom x.1 = 0
        rw [← hy]
        exact y.2
  -- the cone of `g`
  · rintro ⟨t, x⟩
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ t
    change ((Submodule.Quotient.mk x.1 : B ⧸ LinearMap.range f.hom),
      (0 : LinearMap.ker f.hom)) = 0 ↔ _
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨a, ha⟩, -⟩
      have ha' : g.hom (f.hom a) = 0 := by
        rw [ha]
        exact x.2
      refine ⟨(Submodule.Quotient.mk c, ⟨a, ha'⟩), ?_⟩
      rw [octM₃_apply]
      exact Prod.ext rfl (Subtype.ext ha)
    · rintro ⟨⟨s, y⟩, e⟩
      obtain ⟨c', rfl⟩ := Submodule.mkQ_surjective _ s
      rw [Submodule.mkQ_apply, octM₃_apply f g] at e
      exact ⟨⟨y.1, congrArg Subtype.val (Prod.ext_iff.1 e).2⟩, rfl⟩
  -- the cone of `f`
  · rintro ⟨t, x⟩
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ t
    rw [Submodule.mkQ_apply, octM₁_apply f g]
    constructor
    · intro e
      have hb : (Submodule.Quotient.mk (g.hom b) : C ⧸ LinearMap.range (f ≫ g).hom) = 0 :=
        congrArg Prod.fst e
      have hx : x = 0 := Subtype.ext (congrArg (fun s => (s.2 : A)) e)
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
      subst hx
      refine ⟨(0, ⟨b - f.hom a, ?_⟩), ?_⟩
      · show g.hom (b - f.hom a) = 0
        rw [map_sub, sub_eq_zero]
        exact ha.symm
      · change ((Submodule.Quotient.mk (b - f.hom a) : B ⧸ LinearMap.range f.hom),
          (0 : LinearMap.ker f.hom)) = _
        refine Prod.ext ((Submodule.Quotient.eq _).2 ⟨-a, ?_⟩) rfl
        rw [map_neg]
        abel
    · rintro ⟨⟨s, y⟩, e⟩
      change ((Submodule.Quotient.mk y.1 : B ⧸ LinearMap.range f.hom),
        (0 : LinearMap.ker f.hom)) = _ at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨a, ha⟩ := (Submodule.Quotient.eq _).1 e₁
      have hx : (x : A) = 0 := (congrArg Subtype.val e₂).symm
      have hy : g.hom y.1 = 0 := y.2
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨-a, ?_⟩) (Subtype.ext hx)
      show g.hom (f.hom (-a)) = g.hom b
      rw [map_neg, map_neg, ha, map_sub, hy, zero_sub, neg_neg]

/-- The cone triangles of `f`, `g` and their composite fit into an octahedron. -/
def octahedronCone :
    Octahedron (u₁₂ := f) (u₂₃ := g) rfl
      (coneQ_mem f) (coneQ_mem g) (coneQ_mem (f ≫ g)) where
  m₁ := octM₁ f g
  m₃ := octM₃ f g
  comm₁ := rfl
  comm₂ := ModuleCat.hom_ext (LinearMap.ext fun s => by
    obtain ⟨t, x⟩ := s
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ t
    rfl)
  comm₃ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext rfl (Subtype.ext (map_zero f.hom)))
  comm₄ := ModuleCat.hom_ext (LinearMap.ext fun s => by
    obtain ⟨t, x⟩ := s
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ t
    rfl)
  mem := octahedronCone_exTri f g

end Octahedron

instance : IsTriangulated Q :=
  IsTriangulated.mk' fun _ _ _ p q =>
    ⟨_, _, _, _, _, _, p, q, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp,
      _, _, coneQ_mem p, _, _, coneQ_mem q, _, _, coneQ_mem (p ≫ q),
      ⟨octahedronCone p q⟩⟩

open _root_.AlgebraicGeometry
open ZeroObject

/-- A t-structure on `Vect` with its trivial shift: all objects are `≤ n` and only the
zero objects are `≥ n`. (Since `V⟦1⟧ = V`, the classes `≤ n` and `≥ n` of a t-structure cannot
depend on `n`.) -/
def tStructureQ :
    TStructure Q where
  le _ := ⊤
  ge _ := fun V => IsZero V
  le_isClosedUnderIsomorphisms := fun _ => ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms := fun _ => ⟨fun j hU => hU.of_iso j.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ k _ _ _ hU := (shiftFunctor Q k).map_isZero hU
  zero' _ _ _ _ hU := hU.eq_of_tgt _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one U := ⟨U, 0, trivial, isZero_zero Q, 𝟙 U, 0, 0,
    contractible_distinguished U⟩

/-- The line `ℚ` is compact in `Vect`. -/
theorem isHomCoproductCompact_rat :
    IsHomCoproductCompact (ModuleCat.of ℚ ℚ : Q) :=
  isHomCoproductCompact_of_finite _

/-- If `P` holds exactly for the compact objects of `Vect`, then `Vect` is the
ind-completion of `P`, since `P` is then the essential image of `Vect^fd`. -/
theorem isIndCompletion_of_iff
    (P : ObjectProperty Q) (hP : ∀ X, P X ↔ IsHomCoproductCompact X) :
    ObjectProperty.IsIndCompletion.{0} P := by
  obtain ⟨_, hc, _⟩ := isIndCompletion_constr
  have same : P = constr.ι.essImage :=
    funext fun V => propext ((hP V).trans (hc V).symm)
  rw [same]
  exact isIndCompletion_constr

/-- A vector space is finite-dimensional if and only if it is compact. -/
theorem finite_iff_isHomCoproductCompact (U : Q) :
    Module.Finite ℚ U ↔ IsHomCoproductCompact U :=
  ⟨fun _ => isHomCoproductCompact_of_finite U, finite_of_isHomCoproductCompact U⟩

/-- Tensoring with `V` preserves coproducts, being left adjoint to `Hom(V, -)`. -/
theorem tensorLeft_continuous (V : Q) (I : Type) :
    PreservesColimitsOfShape (Discrete I) (tensorLeft V) := by
  infer_instance

/-- The tensor product of two finite-dimensional spaces is finite-dimensional. -/
theorem constr_tensor {U V : Q} (hU : constr U) (hV : constr V) : constr (U ⊗ V) := by
  have : Module.Finite ℚ U := hU
  have : Module.Finite ℚ V := hV
  exact inferInstanceAs (Module.Finite ℚ (TensorProduct ℚ U V))

/-- The tensor unit `ℚ` lies in `Vect^fd`. -/
theorem constr_unit :
    constr (𝟙_ Q) := inferInstanceAs (Module.Finite ℚ ℚ)

/-- Tensoring with `M` on the left is compatible with the shift, as `X⟦n⟧ = X`. -/
@[instance_reducible]
def tensorLeftCommShift (M : Q) :
    (tensorLeft M).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext W w
    simp only [NatTrans.comp_app, Iso.trans_hom, Functor.CommShift.isoZero]
    have fixed := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (whiskerLeft_id M W)) w
    exact fixed.symm
  commShiftIso_add _ _ := by
    ext W w
    simp only [NatTrans.comp_app, Iso.trans_hom,
      Functor.CommShift.isoAdd', Functor.CommShift.isoAdd]
    have fixed := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (whiskerLeft_id M W)) w
    exact fixed.symm

/-- Since vector spaces are flat, `M ⊗_ℚ -` is exact and hence sends exact triangles to
exact triangles. -/
theorem tensorLeft_isTriangulated (M : Q) :
    letI := tensorLeftCommShift M
    (tensorLeft M).IsTriangulated := by
  let := tensorLeftCommShift M
  have flat {U V W : Q} (a : U ⟶ V) (b : V ⟶ W) (hab : Ex a b) : Ex (M ◁ a) (M ◁ b) :=
    Module.Flat.lTensor_exact M hab
  refine ⟨fun D hD => ?_⟩
  obtain ⟨e₁₂, e₂₃, e₃₁⟩ := hD
  refine ⟨flat _ _ e₁₂, flat _ _ e₂₃, ?_⟩
  -- the third map of the image triangle carries an extra identity from the shift
  change Ex (M ◁ D.mor₃ ≫ 𝟙 _) (M ◁ D.mor₁)
  rw [Category.comp_id]
  exact flat _ _ e₃₁

open SingularSupportBettiDualitySanity
  (isHomCoproductCompact_of_iso)

/-- If `P` singles out the compact objects of `Vect`, then `Vect` serves as `Ind(P)`; the
functor `ins` is the inclusion of `P` and `un-ren` is the identity. -/
def renOfCompact (P : ObjectProperty Q)
    (hP : ∀ X, P X ↔ IsHomCoproductCompact X) :
    P.Renormalization.{1, 0} where
  Ren := Q
  ins := P.ι
  fullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
  isIndCompletion := isIndCompletion_of_iff _ fun W => by
    constructor
    · rintro ⟨d, ⟨i⟩⟩
      exact isHomCoproductCompact_of_iso i ((hP _).1 d.property)
    · exact fun hW => ⟨⟨W, (hP W).2 hW⟩, ⟨Iso.refl _⟩⟩
  unRen := 𝟭 Q
  commShift :=
    Functor.CommShift.id Q
  isTriangulated := inferInstanceAs (Functor.IsTriangulated (𝟭 Q))
  preservesCoproducts := fun _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 Q))
  insUnRen := Functor.rightUnitor _

/-- The zero category, as the modules over the zero ring. -/
abbrev Q₀ : Type 1 :=
  ModuleCat.{0} PUnit.{1}

/-- Every module over the zero ring is zero. -/
theorem isZero_Q₀ (V : Q₀) : IsZero V :=
  have : Subsingleton V := Module.subsingleton PUnit.{1} V
  ModuleCat.isZero_of_subsingleton V

instance : HasShift Q₀ ℤ :=
  hasShiftMk Q₀ ℤ (trivialShiftCore Q₀)

instance (k : ℤ) :
    (shiftFunctor Q₀ k).Additive :=
  inferInstanceAs (𝟭 Q₀).Additive

instance : Pretriangulated Q₀ where
  distinguishedTriangles := {_D | True}
  isomorphic_distinguished _ _ _ _ := trivial
  contractible_distinguished _ := trivial
  distinguished_cocone_triangle _ := ⟨ModuleCat.of PUnit.{1} PUnit.{1}, 0, 0, trivial⟩
  rotate_distinguished_triangle _ := ⟨fun _ => trivial, fun _ => trivial⟩
  complete_distinguished_triangle_morphism _ _ _ _ _ _ _ :=
    ⟨0, (isZero_Q₀ _).eq_of_src _ _, (isZero_Q₀ _).eq_of_src _ _⟩

instance : IsTriangulated Q₀ where
  octahedron_axiom := by
    intros
    exact ⟨{
      m₁ := 0
      m₃ := 0
      comm₁ := (isZero_Q₀ _).eq_of_src _ _
      comm₂ := (isZero_Q₀ _).eq_of_src _ _
      comm₃ := (isZero_Q₀ _).eq_of_src _ _
      comm₄ := (isZero_Q₀ _).eq_of_src _ _
      mem := trivial }⟩

/-- The t-structure on the zero category. -/
def tStructureQ₀ :
    TStructure Q₀ where
  le _ := ⊤
  ge _ := ⊤
  le_isClosedUnderIsomorphisms := fun _ => ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms := fun _ => ⟨fun _ _ => trivial⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ _ _ := (isZero_Q₀ _).eq_of_src _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one U := ⟨U, 0, trivial, trivial, 𝟙 U, 0, 0,
    contractible_distinguished U⟩

/-- On the zero category, tensoring is compatible with the shift. -/
@[instance_reducible]
def tensorLeftCommShift₀ (M : Q₀) :
    (tensorLeft M).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero :=
    Iso.ext (NatTrans.ext (funext fun _ => (isZero_Q₀ _).eq_of_src _ _))
  commShiftIso_add _ _ :=
    Iso.ext (NatTrans.ext (funext fun _ => (isZero_Q₀ _).eq_of_src _ _))

/-- On the zero category, tensoring is triangulated. -/
theorem tensorLeft_isTriangulated₀ (M : Q₀) :
    letI := tensorLeftCommShift₀ M
    (tensorLeft M).IsTriangulated := by
  let := tensorLeftCommShift₀ M
  exact ⟨fun _ _ => trivial⟩

/-- A possible value of `Shv(Y)`, with its constructible objects and tensor product. -/
structure PointFibre where
  /-- `Shv(Y)`. -/
  Shv : Type 1
  [category : Category.{0} Shv]
  [preadditive : Preadditive Shv]
  [hasZeroObject : HasZeroObject Shv]
  [hasShift : HasShift Shv ℤ]
  [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor Shv n).Additive]
  [pretriangulated : Pretriangulated Shv]
  [isTriangulated : IsTriangulated Shv]
  /-- The t-structure. -/
  tStructure : TStructure Shv
  /-- `Shv(Y)^constr`. -/
  constr : ObjectProperty Shv
  isIndCompletion : ObjectProperty.IsIndCompletion.{0} constr
  [monoidal : MonoidalCategory Shv]
  [symmetric : SymmetricCategory Shv]
  continuous : ∀ (F : Shv) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft F)
  /-- `F ⊗ -` commutes with the shift. -/
  commShift : ∀ F : Shv, (tensorLeft F).CommShift ℤ
  isTriangulated_tensorLeft : ∀ F : Shv,
    letI := commShift F
    (tensorLeft F).IsTriangulated
  constr_tensor : ∀ {F G : Shv}, constr F → constr G → constr (F ⊗ G)
  constr_unit : constr (𝟙_ Shv)

attribute [instance] PointFibre.category PointFibre.preadditive PointFibre.hasZeroObject
  PointFibre.hasShift PointFibre.shiftFunctor_additive PointFibre.pretriangulated
  PointFibre.isTriangulated

/-- The value `Vect`. -/
def vectFibre : PointFibre where
  Shv := Q
  tStructure := tStructureQ
  constr := constr
  isIndCompletion := isIndCompletion_of_iff constr finite_iff_isHomCoproductCompact
  continuous := tensorLeft_continuous
  commShift := tensorLeftCommShift
  isTriangulated_tensorLeft := tensorLeft_isTriangulated
  constr_tensor := constr_tensor
  constr_unit := constr_unit

/-- The value `0`. -/
def zeroFibre : PointFibre where
  Shv := Q₀
  tStructure := tStructureQ₀
  constr := ⊤
  isIndCompletion := SheafTheoryRenormalizedSanity.isIndCompletion_top_of_isZero
    (fun _ => inferInstance) isZero_Q₀
  continuous := fun _ _ => inferInstance
  commShift := tensorLeftCommShift₀
  isTriangulated_tensorLeft := tensorLeft_isTriangulated₀
  constr_tensor := fun _ _ => trivial
  constr_unit := trivial

open Classical in
/-- `Vect` if `T*Y` has a point, and `0` otherwise. -/
def pointFibre (Y : Over (Spec (CommRingCat.of ℚ))) : PointFibre :=
  if Nonempty (ComplementaryLemmas.CotangentVector Y) then vectFibre else zeroFibre

/-- `Shv(Y) = 0` if `T*Y = ∅`. -/
theorem isZero_pointFibre {Y : Over (Spec (CommRingCat.of ℚ))} (F : (pointFibre Y).Shv)
    (h : ¬ Nonempty (ComplementaryLemmas.CotangentVector Y)) : IsZero F := by
  have e : pointFibre Y = zeroFibre := if_neg h
  revert F
  rw [e]
  exact isZero_Q₀

/-- The point sheaf theory. `Shv(Y) = Vect` for every `Y` with `T*Y ≠ ∅`, and `Shv(Y) = 0`
if `T*Y = ∅`; `SingSupp(F) = T*Y` for `F ≠ 0` and `SingSupp(0) = ∅`. -/
def pointTheory : MicrolocalSheafTheory.{1, 0, 0} ℚ :=
  { Shv := fun Y => (pointFibre Y).Shv
    category := fun Y => (pointFibre Y).category
    preadditive := fun Y => (pointFibre Y).preadditive
    hasZeroObject := fun Y => (pointFibre Y).hasZeroObject
    hasShift := fun Y => (pointFibre Y).hasShift
    shiftFunctor_additive := fun Y => (pointFibre Y).shiftFunctor_additive
    pretriangulated := fun Y => (pointFibre Y).pretriangulated
    isTriangulated := fun Y => (pointFibre Y).isTriangulated
    tStructure := fun Y => (pointFibre Y).tStructure
    singSupp := fun F => {_x | ¬ IsZero F}
    isClosed_singSupp := fun F => by by_cases h : IsZero F <;> simp [h]
    singSupp_eq_empty := by
      intros
      rename_i h
      exact Set.eq_empty_of_forall_notMem fun _ hx => hx h
    isZero_of_singSupp_eq_empty := by
      intros
      rename_i h
      by_contra hF
      refine hF (isZero_pointFibre _ ?_)
      rintro ⟨x⟩
      exact Set.eq_empty_iff_forall_notMem.1 h x hF
    conical_singSupp := fun _ _ hx _ _ => hx
    singSupp_eq_of_iso := fun e => Set.ext fun _ =>
      not_congr ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
    singSupp_truncLE_subset := fun _ _ _ h hF => h (Functor.map_isZero _ hF)
    singSupp_truncGE_subset := fun _ _ _ h hF => h (Functor.map_isZero _ hF)
    singSupp_shift := fun F n => Set.ext fun _ => not_congr ⟨fun h =>
      ((shiftFunctor _ (-n)).map_isZero h).of_iso
        ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app F).symm,
      fun h => (shiftFunctor _ n).map_isZero h⟩
    singSupp_subset_union_of_distinguished := fun T hT _ h => Classical.byContradiction fun h' =>
      h (Triangle.isZero₂_of_isZero₁₃ T hT (not_not.1 fun h₁ => h' (Or.inl h₁))
        (not_not.1 fun h₃ => h' (Or.inr h₃))) }

/-- The tensor product on `Shv(Y)`, which is `⊗_ℚ` where `Shv(Y) = Vect`. -/
abbrev pointTensor (Y : Over (Spec (CommRingCat.of ℚ))) :
    MonoidalCategory (pointTheory.Shv Y) :=
  (pointFibre Y).monoidal

/-- This tensor product is symmetric. -/
abbrev pointSymmetric (Y : Over (Spec (CommRingCat.of ℚ))) :
    @SymmetricCategory _ _ (pointTensor Y) :=
  (pointFibre Y).symmetric

/-- The point sheaf-theoretic context: `Shv(Y) = Vect` (or `0` if `T*Y = ∅`),
`Shv(Y)^constr = Vect^fd` (the compact objects, so `Vect = Ind(Vect^fd)`), and
`⊗^* = ⊗^! = ⊗_ℚ`, symmetric and continuous in each variable, with `Vect^fd` closed under `⊗` and
containing the unit `ℚ`.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
def pointContext : SheafTheoreticContext.{1, 0, 0} ℚ where
  toMicrolocalSheafTheory := pointTheory
  constr Y := (pointFibre Y).constr
  isIndCompletion Y _ := (pointFibre Y).isIndCompletion
  star := pointTensor
  shriek := pointTensor
  starSymmetric := pointSymmetric
  shriekSymmetric := pointSymmetric
  star_continuous Y := (pointFibre Y).continuous
  shriek_continuous Y := (pointFibre Y).continuous
  star_commShift Y := (pointFibre Y).commShift
  shriek_commShift Y := (pointFibre Y).commShift
  star_isTriangulated Y := (pointFibre Y).isTriangulated_tensorLeft
  shriek_isTriangulated Y := (pointFibre Y).isTriangulated_tensorLeft
  star_constr Y _ _ := (pointFibre Y).constr_tensor
  shriek_constr Y _ _ := (pointFibre Y).constr_tensor
  star_unit Y := (pointFibre Y).constr_unit
  shriek_unit Y := (pointFibre Y).constr_unit

-- There are no witnesses here for sheaves on stacks over `pointTheory`. `SheavesOnStack` needs an
-- `ComplementaryLemmas.SheafFamily`, and `pointTheory` seems to have none (an informal argument, not checked
-- in Lean): by `descent` for the two components of `Spec ℚ ⊔ Spec ℚ`, its sheaves would be
-- `Vect × Vect`, but `pointTheory` gives `Vect`.


section Etale

attribute [local instance]
  HasDerivedCategory.standard

/-- The triangulated category `D(Sh(X_ét, ℚ))`, the étale version of `Shv(X)`. The
coefficients are `ULift ℚ` because Mathlib's construction asks for `ModuleCat.{u} R` with
`R : Type u`. -/
abbrev EtaleShv (X : _root_.AlgebraicGeometry.Scheme.{0}) :=
  DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℚ)))

example (X : _root_.AlgebraicGeometry.Scheme.{0}) :
    IsTriangulated (EtaleShv X) :=
  inferInstance

/-- The étale `Shv(X)` with its standard t-structure, as the field `tStructure`
requires. -/
def etaleTStructure (X : _root_.AlgebraicGeometry.Scheme.{0}) :
    TStructure (EtaleShv X) :=
  DerivedCategory.TStructure.t

end Etale

end Renormalized
end RT.Witnesses.AlgebraicGeometry.SheafTheory
