import Canon.Topology.VectorBundle.GComplex.WithSupport
import Canon.Topology.VectorBundle.GComplex.Acyclic.Sanity

/-!
# Tests for the semigroup `L_G(X, A)` and for direct sums of complexes of `G`-vector bundles
-/

namespace Topology

open Bundle Module

universe u v w

namespace GVectorBundle

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {E E' F F' : GVectorBundle.{u, v, w} G X}

attribute [local instance] sumTopologicalSpace

/-- The fibre of `E ⊕ F` over `x` is `E_x × F_x`: its dimension is the sum of the dimensions of
`E_x` and `F_x`. -/
theorem finrank_fiber_sum (E F : GVectorBundle.{u, v, w} G X) (x : X) :
    finrank ℂ ((E.sum F).Fiber x) = finrank ℂ (E.Fiber x) + finrank ℂ (F.Fiber x) := by
  have h₁ := finiteDimensional_fiber E x
  have h₂ := finiteDimensional_fiber F x
  exact Module.finrank_prod

/-- The group acts on `E ⊕ F` by its actions on `E` and on `F`: if `g` sends `v` in `E_x` to `v'`
and `w` in `F_x` to `w'`, then it sends `(v, w)` to `(v', w')`. -/
theorem smul_mk_sum (E F : GVectorBundle.{u, v, w} G X) (g : G) (x : X) (v : E.Fiber x)
    (w : F.Fiber x) (v' : E.Fiber (g • x)) (w' : F.Fiber (g • x))
    (hv : g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, v'⟩)
    (hw : g • (⟨x, w⟩ : TotalSpace ℂ F.Fiber) = ⟨g • x, w'⟩) :
    g • (⟨x, (v, w)⟩ : TotalSpace ℂ (E.sum F).Fiber) = ⟨g • x, (v', w')⟩ :=
  sum_ext (z := sumSMul E F g ⟨x, (v, w)⟩) hv ((sumSnd_sumSMul E F g _).trans hw)

/-- A map to the total space of `E ⊕ F` is continuous exactly when its components in `E` and in
`F` are. -/
theorem continuous_sum_iff {Y : Type*} [TopologicalSpace Y]
    (f : Y → TotalSpace ℂ (E.sum F).Fiber) :
    Continuous f ↔ (Continuous fun y => (⟨(f y).proj, (f y).snd.1⟩ : TotalSpace ℂ E.Fiber)) ∧
      Continuous fun y => (⟨(f y).proj, (f y).snd.2⟩ : TotalSpace ℂ F.Fiber) :=
  ⟨fun h => ⟨continuous_sumFst.comp h, continuous_sumSnd.comp h⟩,
    fun h => continuous_sum_rng h.1 h.2⟩

/-- The direct sum of two homomorphisms acts on the fibres by the product of their linear maps:
`(f ⊕ f') (x, (v, w)) = (x, (f v, f' w))`. -/
theorem Hom.sum_toFun_mk (f : E.Hom E') (f' : F.Hom F') (x : X) (v : E.Fiber x) (w : F.Fiber x) :
    (f.sum f').toFun ⟨x, (v, w)⟩ = ⟨x, (f.fiberMap x v, f'.fiberMap x w)⟩ :=
  sum_ext (z := Hom.sumFun f f' ⟨x, (v, w)⟩) (f.toFun_mk x v)
    ((Hom.sumSnd_sumFun f f' _).trans (f'.toFun_mk x w))

/-- The projection of `E ⊕ F` to `E`, a homomorphism of `G`-vector bundles. -/
def sumFstHom (E F : GVectorBundle.{u, v, w} G X) : (E.sum F).Hom E where
  toFun := sumFst
  continuous_toFun := continuous_sumFst
  toFun_smul _ _ := rfl
  exists_linearMap_mk x := ⟨LinearMap.fst ℂ (E.Fiber x) (F.Fiber x), fun _ => rfl⟩

/-- The projection of `E ⊕ F` to `F`, a homomorphism of `G`-vector bundles. -/
def sumSndHom (E F : GVectorBundle.{u, v, w} G X) : (E.sum F).Hom F where
  toFun := sumSnd
  continuous_toFun := continuous_sumSnd
  toFun_smul g z := sumSnd_sumSMul E F g z
  exists_linearMap_mk x := ⟨LinearMap.snd ℂ (E.Fiber x) (F.Fiber x), fun _ => rfl⟩

/-- The inclusion of `E` in `E ⊕ F`, a homomorphism of `G`-vector bundles. -/
def sumInlHom (E F : GVectorBundle.{u, v, w} G X) : E.Hom (E.sum F) where
  toFun y := ⟨y.proj, (y.snd, 0)⟩
  continuous_toFun := continuous_sum_rng continuous_id
    ((continuous_zeroSection F).comp (continuous_proj E))
  toFun_smul g y := by
    obtain ⟨x, v⟩ := y
    obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
    rw [hL]
    exact (smul_mk_sum E F g x v 0 (L v) 0 (hL v) (smul_mk_zero F g x)).symm
  exists_linearMap_mk x := ⟨LinearMap.inl ℂ (E.Fiber x) (F.Fiber x), fun _ => rfl⟩

/-- The inclusion of `F` in `E ⊕ F`, a homomorphism of `G`-vector bundles. -/
def sumInrHom (E F : GVectorBundle.{u, v, w} G X) : F.Hom (E.sum F) where
  toFun y := ⟨y.proj, (0, y.snd)⟩
  continuous_toFun := continuous_sum_rng ((continuous_zeroSection E).comp (continuous_proj F))
    continuous_id
  toFun_smul g y := by
    obtain ⟨x, w⟩ := y
    obtain ⟨L, hL⟩ := F.exists_linearMap_smul_mk g x
    rw [hL]
    exact (smul_mk_sum E F g x 0 w 0 (L w) (smul_mk_zero E g x) (hL w)).symm
  exists_linearMap_mk x := ⟨LinearMap.inr ℂ (E.Fiber x) (F.Fiber x), fun _ => rfl⟩

/-- The direct sum has the property of a product: the homomorphisms to `E ⊕ F` are the pairs of a
homomorphism to `E` and a homomorphism to `F`. -/
theorem exists_hom_sum {H : GVectorBundle.{u, v, w} G X} (f : H.Hom E) (f' : H.Hom F) :
    ∃ k : H.Hom (E.sum F), ∀ z, (sumFstHom E F).toFun (k.toFun z) = f.toFun z ∧
      (sumSndHom E F).toFun (k.toFun z) = f'.toFun z :=
  ⟨⟨fun z => sumMk (f.toFun z) (f'.toFun z) (Hom.proj_toFun_eq f f' rfl),
    continuous_sum_rng f.continuous_toFun
      (f'.continuous_toFun.congr fun _ => (sumSnd_sumMk _ _ _).symm),
    fun g z => sum_ext
      (z := sumMk (f.toFun (g • z)) (f'.toFun (g • z)) (Hom.proj_toFun_eq f f' rfl))
      (f.toFun_smul g z) (((sumSnd_sumMk _ _ _).trans (f'.toFun_smul g z)).trans
        ((sumSnd_sumSMul E F g _).trans (congrArg (g • ·) (sumSnd_sumMk _ _ _))).symm),
    fun x => ⟨(f.fiberMap x).prod (f'.fiberMap x), fun v =>
      sum_ext (z := sumMk (f.toFun ⟨x, v⟩) (f'.toFun ⟨x, v⟩) (Hom.proj_toFun_eq f f' rfl))
        (f.toFun_mk x v) ((sumSnd_sumMk _ _ _).trans (f'.toFun_mk x v))⟩⟩,
    fun z => ⟨rfl, sumSnd_sumMk (f.toFun z) (f'.toFun z) (Hom.proj_toFun_eq f f' rfl)⟩⟩

/-- The homomorphism `E ⊕ F → F ⊕ E` that exchanges the two summands. -/
def sumCommHom (E F : GVectorBundle.{u, v, w} G X) : (E.sum F).Hom (F.sum E) where
  toFun z := ⟨z.proj, (z.snd.2, z.snd.1)⟩
  continuous_toFun := continuous_sum_rng continuous_sumSnd continuous_sumFst
  toFun_smul g z :=
    sum_ext (sumSnd_sumSMul E F g z)
      (sumSnd_sumSMul F E g ⟨z.proj, (z.snd.2, z.snd.1)⟩).symm
  exists_linearMap_mk x :=
    ⟨(LinearEquiv.prodComm ℂ (E.Fiber x) (F.Fiber x)).toLinearMap, fun _ => rfl⟩

end General

end GVectorBundle

namespace GComplex

open _root_.Topology.GVectorBundle

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : Set X}

/-- The projection of `E^• ⊕ F^•` to `E^•`, a morphism of complexes. -/
def sumFstHom (E F : GComplex.{u, v, w} G X) : (E.sum F).Hom E where
  f i := GVectorBundle.sumFstHom (E.obj i) (F.obj i)
  comm _ _ := rfl

/-- The projection of `E^• ⊕ F^•` to `F^•`, a morphism of complexes. -/
def sumSndHom (E F : GComplex.{u, v, w} G X) : (E.sum F).Hom F where
  f i := GVectorBundle.sumSndHom (E.obj i) (F.obj i)
  comm i z := Hom.sumSnd_sumFun (E.d i) (F.d i) z

/-- The inclusion of `E^•` in `E^• ⊕ F^•`, a morphism of complexes. -/
def sumInlHom (E F : GComplex.{u, v, w} G X) : E.Hom (E.sum F) where
  f i := GVectorBundle.sumInlHom (E.obj i) (F.obj i)
  comm i z :=
    sum_ext (z' := Hom.sumFun (E.d i) (F.d i) ⟨z.proj, (z.snd, 0)⟩) rfl
      ((congrArg (fun x => (⟨x, 0⟩ : TotalSpace ℂ (F.obj (i + 1)).Fiber))
        ((E.d i).proj_toFun_self z)).trans (((F.d i).toFun_zero z.proj).symm.trans
          (Hom.sumSnd_sumFun (E.d i) (F.d i) ⟨z.proj, (z.snd, 0)⟩).symm))

/-- The inclusion of `F^•` in `E^• ⊕ F^•`, a morphism of complexes. -/
def sumInrHom (E F : GComplex.{u, v, w} G X) : F.Hom (E.sum F) where
  f i := GVectorBundle.sumInrHom (E.obj i) (F.obj i)
  comm i z :=
    sum_ext (z' := Hom.sumFun (E.d i) (F.d i) ⟨z.proj, (0, z.snd)⟩)
      ((congrArg (fun x => (⟨x, 0⟩ : TotalSpace ℂ (E.obj (i + 1)).Fiber))
        ((F.d i).proj_toFun_self z)).trans ((E.d i).toFun_zero z.proj).symm)
      (Hom.sumSnd_sumFun (E.d i) (F.d i) ⟨z.proj, (0, z.snd)⟩).symm

/-- The differential of a direct sum of complexes is `d ⊕ d`: it sends `(x, (v, w))` to
`(x, (d v, d w))`. -/
theorem sum_d_toFun_mk (E F : GComplex.{u, v, w} G X) (i : ℤ) (x : X) (v : (E.obj i).Fiber x)
    (w : (F.obj i).Fiber x) : ((E.sum F).d i).toFun ⟨x, (v, w)⟩ =
      ⟨x, ((E.d i).fiberMap x v, (F.d i).fiberMap x w)⟩ :=
  GVectorBundle.Hom.sum_toFun_mk (E.d i) (F.d i) x v w

/-- Isomorphic complexes have terms of the same rank over every point. -/
theorem Isomorphic.finrank_fiber_eq {E F : GComplex.{u, v, w} G X} (h : E.Isomorphic F) (i : ℤ)
    (x : X) : finrank ℂ ((E.obj i).Fiber x) = finrank ℂ ((F.obj i).Fiber x) := by
  obtain ⟨f, f', h₁, h₂⟩ := h
  have hba : ∀ v, (f'.f i).fiberMap x ((f.f i).fiberMap x v) = v := fun v => by
    have h := h₁ i ⟨x, v⟩
    rw [(f.f i).toFun_mk, (f'.f i).toFun_mk] at h
    exact TotalSpace.mk_inj.1 h
  have hab : ∀ v, (f.f i).fiberMap x ((f'.f i).fiberMap x v) = v := fun v => by
    have h := h₂ i ⟨x, v⟩
    rw [(f'.f i).toFun_mk, (f.f i).toFun_mk] at h
    exact TotalSpace.mk_inj.1 h
  exact (LinearEquiv.ofLinearMap ((f.f i).fiberMap x) ((f'.f i).fiberMap x) (LinearMap.ext hab)
    (LinearMap.ext hba)).finrank_eq

/-- Isomorphic complexes carry the same scalar actions over a point `x₀`: if `g` acts on the
non-zero fibre `E^i_{x₀}` as multiplication by `c` and on `F^i_{x₀}` as multiplication by `c'`,
then `c = c'`. -/
theorem Isomorphic.eq_of_smul_mk {E F : GComplex.{u, v, w} G X} (h : E.Isomorphic F) (i : ℤ)
    (g : G) (x₀ : X) (c c' : ℂ)
    (hE : ∀ v : (E.obj i).Fiber x₀, g • (⟨x₀, v⟩ : TotalSpace ℂ (E.obj i).Fiber) = ⟨x₀, c • v⟩)
    (hF : ∀ v : (F.obj i).Fiber x₀, g • (⟨x₀, v⟩ : TotalSpace ℂ (F.obj i).Fiber) = ⟨x₀, c' • v⟩)
    (hn : Nontrivial ((E.obj i).Fiber x₀)) : c = c' := by
  obtain ⟨f, f', h₁, -⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : (E.obj i).Fiber x₀)
  have h := (f.f i).toFun_smul g ⟨x₀, v⟩
  rw [hE, (f.f i).toFun_mk, (f.f i).toFun_mk, hF, map_smul] at h
  have h0 : (f.f i).fiberMap x₀ v ≠ 0 := fun h0 => hv (by
    have h' := h₁ i ⟨x₀, v⟩
    rw [(f.f i).toFun_mk, h0, (f'.f i).toFun_mk_zero] at h'
    exact (TotalSpace.mk_inj.1 h').symm)
  exact smul_left_injective ℂ h0 (TotalSpace.mk_inj.1 h)

/-- The direct sum of complexes is commutative up to isomorphism. -/
theorem Isomorphic.sum_comm (E F : GComplex.{u, v, w} G X) :
    (E.sum F).Isomorphic (F.sum E) :=
  ⟨⟨fun i => sumCommHom (E.obj i) (F.obj i), fun i z =>
      sum_ext (Hom.sumSnd_sumFun (E.d i) (F.d i) z)
        (Hom.sumSnd_sumFun (F.d i) (E.d i) ((sumCommHom (E.obj i) (F.obj i)).toFun z)).symm⟩,
    ⟨fun i => sumCommHom (F.obj i) (E.obj i), fun i z =>
      sum_ext (Hom.sumSnd_sumFun (F.d i) (E.d i) z)
        (Hom.sumSnd_sumFun (E.d i) (F.d i) ((sumCommHom (F.obj i) (E.obj i)).toFun z)).symm⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

namespace WithSupport

/-- The sum of the classes of two complexes is the class of their direct sum. -/
theorem mk_add_mk (E F : GComplex.{u, v, w} G X) (hE : E.HasCompactSupportOff A)
    (hF : F.HasCompactSupportOff A) : mk E hE + mk F hF = mk (E.sum F) (hE.sum hF) :=
  rfl

/-- Two complexes have the same class in `L_G(X, A)` exactly when they are isomorphic. -/
theorem mk_eq_mk_iff (E F : GComplex.{u, v, w} G X) (hE : E.HasCompactSupportOff A)
    (hF : F.HasCompactSupportOff A) : mk E hE = mk F hF ↔ E.Isomorphic F :=
  Quotient.eq (r := withSupportSetoid G X A)

/-- Every element of `L_G(X, A)` is the class of a complex. -/
theorem exists_eq_mk (x : WithSupport.{u, v, w} G X A) :
    ∃ (E : GComplex.{u, v, w} G X) (hE : E.HasCompactSupportOff A), x = mk E hE :=
  Quotient.inductionOn x fun E => ⟨E.1, E.2, rfl⟩

/-- The semigroup `L_G(X, A)` is commutative. -/
theorem add_comm' (x y : WithSupport.{u, v, w} G X A) : x + y = y + x := by
  obtain ⟨E, hE, rfl⟩ := exists_eq_mk x
  obtain ⟨F, hF, rfl⟩ := exists_eq_mk y
  exact (mk_eq_mk_iff _ _ _ _).2 (Isomorphic.sum_comm E F)

/-- The support of an element of `L_G(X, A)`, the support of any complex in the class. -/
def support (x : WithSupport.{u, v, w} G X A) : Set X :=
  Quotient.liftOn x (fun E => E.1.support) fun _ _ h => Isomorphic.support_eq h

/-- The support of a sum in `L_G(X, A)` is the union of the supports. -/
theorem support_add (x y : WithSupport.{u, v, w} G X A) :
    (x + y).support = x.support ∪ y.support := by
  obtain ⟨E, hE, rfl⟩ := exists_eq_mk x
  obtain ⟨F, hF, rfl⟩ := exists_eq_mk y
  exact support_sum E F

/-- The support of a sum in `L_G(X, A)` is compact. -/
theorem isCompact_support_add (x y : WithSupport.{u, v, w} G X A) :
    IsCompact (x + y).support := by
  obtain ⟨E, hE, rfl⟩ := exists_eq_mk x
  obtain ⟨F, hF, rfl⟩ := exists_eq_mk y
  exact (hE.sum hF).1

/-- The support of a sum in `L_G(X, A)` does not meet `A`. -/
theorem disjoint_support_add (x y : WithSupport.{u, v, w} G X A) :
    Disjoint (x + y).support A := by
  obtain ⟨E, hE, rfl⟩ := exists_eq_mk x
  obtain ⟨F, hF, rfl⟩ := exists_eq_mk y
  exact Set.disjoint_left.2 fun _ h => (hE.sum hF).2 h

/-- The rank over the point `x₀` of the term of degree `i` of an element of
`L_G(X, A)`. -/
noncomputable def rank (i : ℤ) (x₀ : X) (x : WithSupport.{u, v, w} G X A) : ℕ :=
  Quotient.liftOn x (fun E => finrank ℂ ((E.1.obj i).Fiber x₀))
    fun _ _ h => Isomorphic.finrank_fiber_eq h i x₀

/-- The ranks of the terms are additive on `L_G(X, A)`. -/
theorem rank_add (i : ℤ) (x₀ : X) (x y : WithSupport.{u, v, w} G X A) :
    rank i x₀ (x + y) = rank i x₀ x + rank i x₀ y := by
  obtain ⟨E, hE, rfl⟩ := exists_eq_mk x
  obtain ⟨F, hF, rfl⟩ := exists_eq_mk y
  exact finrank_fiber_sum (E.obj i) (F.obj i) x₀

/-- No element `x` of `L_G(X, A)` with a non-zero term satisfies `x + x = x`: the sum is not a
projection to one of the summands. -/
theorem add_self_ne (x : WithSupport.{u, v, w} G X A) (i : ℤ) (x₀ : X) (h : rank i x₀ x ≠ 0) :
    x + x ≠ x := fun hx => h (by
  have h2 := rank_add i x₀ x x
  rw [hx] at h2
  omega)

end WithSupport

end General

namespace Koszul

open WithSupport

variable {A : Set ℂ}

/-- The support of the Koszul complex of the plane, the origin, is compact and contained in
`ℂ − A` when `0` is not in `A`. -/
theorem hasCompactSupportOff_koszul (m : ℤ) (hA : (0 : ℂ) ∉ A) :
    (koszul m).HasCompactSupportOff A :=
  And.intro (isCompact_support_koszul m) (by
    rw [support_koszul]
    exact Set.singleton_subset_iff.2 hA)

/-- Non-example: when `0` lies in `A` the Koszul complex has no class in `L_G(ℂ, A)`: its
support is not contained in `ℂ − A`. -/
theorem not_hasCompactSupportOff_koszul (m : ℤ) (hA : (0 : ℂ) ∈ A) :
    ¬ (koszul m).HasCompactSupportOff A := fun h =>
  h.2 (zero_mem_support_koszul m) hA

/-- Non-example: the terms of the Koszul complex with zero differentials form a complex with no
class in `L_G(ℂ, A)`: its support, the whole plane, is not compact. -/
theorem not_hasCompactSupportOff_ofObj_koszul (m : ℤ) :
    ¬ (ofObj (koszul m).obj (koszul m).finite_nontrivial).HasCompactSupportOff A := fun h => by
  have h1 := h.1
  rw [support_ofObj_koszul] at h1
  exact noncompact_univ ℂ h1

/-- The class of the Koszul complex of the plane in `L_G(ℂ, A)`, for `0` not in `A`. -/
noncomputable def koszulClass (m : ℤ) (hA : (0 : ℂ) ∉ A) : WithSupport.{0, 0, 0} ℂˣ ℂ A :=
  WithSupport.mk (koszul m) (hasCompactSupportOff_koszul m hA)

/-- The support of a sum of two classes of Koszul complexes is the origin. -/
theorem support_koszulClass_add (m m' : ℤ) (hA : (0 : ℂ) ∉ A) :
    (koszulClass m hA + koszulClass m' hA).support = {0} := by
  rw [support_add]
  show (koszul m).support ∪ (koszul m').support = {0}
  rw [support_koszul, support_koszul, Set.union_self]

/-- The terms of degree `0` and `1` of a sum of two classes of Koszul complexes have rank `2`. -/
theorem rank_koszulClass_add (m m' i : ℤ) (x : ℂ) (hA : (0 : ℂ) ∉ A) :
    WithSupport.rank i x (koszulClass m hA + koszulClass m' hA) =
      if i = 0 ∨ i = 1 then 2 else 0 := by
  rw [rank_add]
  show finrank ℂ (((koszul m).obj i).Fiber x) + finrank ℂ (((koszul m').obj i).Fiber x) = _
  rw [finrank_fiber_koszul, finrank_fiber_koszul]
  split_ifs <;> rfl

/-- A sum of two classes of Koszul complexes is not the class of a Koszul complex. -/
theorem koszulClass_add_ne (m m' m'' : ℤ) (hA : (0 : ℂ) ∉ A) :
    koszulClass m hA + koszulClass m' hA ≠ koszulClass m'' hA := fun h => by
  have h1 := rank_koszulClass_add m m' 0 0 hA
  rw [h] at h1
  have h2 : WithSupport.rank 0 0 (koszulClass m'' hA) = 1 := finrank_fiber_koszul m'' 0 0
  rw [h2] at h1
  norm_num at h1

/-- The classes `x + x` for the Koszul complexes `x` twisted by different powers of the standard
character are different: the group `ℂˣ` acts on the fibres over the origin of the terms of degree
`0` by different characters. -/
theorem koszulClass_add_self_injective (m m' : ℤ) (hA : (0 : ℂ) ∉ A)
    (h : koszulClass m hA + koszulClass m hA = koszulClass m' hA + koszulClass m' hA) :
    m = m' := by
  have hiso : ((koszul m).sum (koszul m)).Isomorphic ((koszul m').sum (koszul m')) :=
    (mk_eq_mk_iff _ _ _ _).1 h
  have key : ∀ k : ℤ, ∀ v : (((koszul k).sum (koszul k)).obj 0).Fiber 0,
      two • (⟨0, v⟩ : TotalSpace ℂ (((koszul k).sum (koszul k)).obj 0).Fiber) =
        ⟨0, ((two ^ k : ℂˣ) : ℂ) • v⟩ := fun k v => by
    have h0 : ∀ u : Fin (Koszul.rank 0) → ℂ,
        two • (⟨0, u⟩ : TotalSpace ℂ ((koszul k).obj 0).Fiber) =
          ⟨two • (0 : ℂ), ((two ^ k : ℂˣ) : ℂ) • u⟩ := fun u => by
      rw [smul_mk_koszul, add_zero]
      rfl
    have h1 := smul_mk_sum ((koszul k).obj 0) ((koszul k).obj 0) two 0 v.1 v.2 _ _
      (h0 v.1) (h0 v.2)
    rw [smul_zero] at h1
    exact h1
  have hn : Nontrivial ((((koszul m).sum (koszul m)).obj 0).Fiber 0) := by
    have hf : finrank ℂ ((((koszul m).sum (koszul m)).obj 0).Fiber 0) = 2 := by
      rw [show ((koszul m).sum (koszul m)).obj 0 = ((koszul m).obj 0).sum ((koszul m).obj 0)
        from rfl, finrank_fiber_sum, finrank_fiber_koszul]
      rfl
    exact Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hf]; norm_num)
  have hc := hiso.eq_of_smul_mk 0 two 0 _ _ (key m) (key m') hn
  have h2 : (two : ℂ) = 2 := rfl
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, h2] at hc
  have hr : (2 : ℝ) ^ m = (2 : ℝ) ^ m' := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hc
    simp only [norm_zpow, Complex.norm_ofNat] at hnorm
    exact hnorm
  exact zpow_right_injective₀ (by norm_num) (by norm_num) hr

/-- The class in `L_G(ℂ, A)` of the acyclic complex `0 → ℂ × ℂ(m) → ℂ × ℂ(m) → 0` whose
differential is the identity. Its support is empty, so that it has a class for every `A`. -/
noncomputable def unitClass (m : ℤ) (A : Set ℂ) : WithSupport.{0, 0, 0} ℂˣ ℂ A :=
  WithSupport.mk (unit m) (And.intro (by rw [support_unit]; exact isCompact_empty)
    (by rw [support_unit]; exact Set.empty_subset _))

/-- Adding the class of an acyclic complex does not change the support. -/
theorem support_koszulClass_add_unitClass (m m' : ℤ) (hA : (0 : ℂ) ∉ A) :
    (koszulClass m hA + unitClass m' A).support = {0} := by
  rw [support_add]
  show (koszul m).support ∪ (unit m').support = {0}
  rw [support_koszul, support_unit, Set.union_empty]

/-- Adding the class of an acyclic complex changes an element of `L_G(ℂ, A)`: the classes are
taken up to isomorphism, and acyclic complexes are not discarded. -/
theorem koszulClass_add_unitClass_ne (m m' : ℤ) (hA : (0 : ℂ) ∉ A) :
    koszulClass m hA + unitClass m' A ≠ koszulClass m hA := fun h => by
  have h1 := rank_add 0 0 (koszulClass m hA) (unitClass m' A)
  rw [h] at h1
  have h2 : WithSupport.rank 0 0 (koszulClass m hA) = 1 := finrank_fiber_koszul m 0 0
  have h3 : WithSupport.rank 0 0 (unitClass m' A) = 1 :=
    finrank_fin_fun (n := Koszul.rank 0) ℂ
  rw [h2, h3] at h1
  norm_num at h1

end Koszul

end GComplex

end Topology
