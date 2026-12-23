import Canon.Topology.VectorBundle.GComplex
import Canon.Topology.VectorBundle.GVectorBundle.Sanity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for complexes of `G`-vector bundles
-/

namespace Topology

open Bundle Module

universe u v w

namespace GVectorBundle

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {E F H : GVectorBundle.{u, v, w} G X}

/-- A homomorphism of `G`-vector bundles commutes with the projections to `X`. -/
theorem Hom.proj_toFun (f : E.Hom F) (z : TotalSpace ℂ E.Fiber) : (f.toFun z).proj = z.proj := by
  obtain ⟨x, v⟩ := z
  obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
  rw [hL]

/-- The linear map `E_x → F_x` that a homomorphism induces on the fibres over `x`. -/
noncomputable def Hom.fiberMap (f : E.Hom F) (x : X) : E.Fiber x →ₗ[ℂ] F.Fiber x :=
  Classical.choose (f.exists_linearMap_mk x)

/-- A homomorphism sends the point `v` of `E_x` to the point `f_x v` of `F_x`. -/
theorem Hom.toFun_mk (f : E.Hom F) (x : X) (v : E.Fiber x) :
    f.toFun ⟨x, v⟩ = ⟨x, f.fiberMap x v⟩ :=
  Classical.choose_spec (f.exists_linearMap_mk x) v

/-- The linear maps on the fibres are determined by the map of total spaces. -/
theorem Hom.fiberMap_eq (f : E.Hom F) (x : X) (L : E.Fiber x →ₗ[ℂ] F.Fiber x)
    (hL : ∀ v : E.Fiber x, f.toFun ⟨x, v⟩ = ⟨x, L v⟩) : f.fiberMap x = L :=
  LinearMap.ext fun v => TotalSpace.mk_inj.1 ((f.toFun_mk x v).symm.trans (hL v))

/-- A homomorphism maps the zero section to the zero section. -/
theorem Hom.toFun_mk_zero (f : E.Hom F) (x : X) :
    f.toFun (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) = ⟨x, 0⟩ := by
  rw [f.toFun_mk, map_zero]

/-- A homomorphism is additive on each fibre. -/
theorem Hom.toFun_mk_add (f : E.Hom F) (x : X) (v v' : E.Fiber x) :
    f.toFun ⟨x, v + v'⟩ = ⟨x, f.fiberMap x v + f.fiberMap x v'⟩ := by
  rw [f.toFun_mk, map_add]

/-- A homomorphism commutes with multiplication by complex scalars on each fibre. -/
theorem Hom.toFun_mk_smul (f : E.Hom F) (x : X) (c : ℂ) (v : E.Fiber x) :
    f.toFun ⟨x, c • v⟩ = ⟨x, c • f.fiberMap x v⟩ := by
  rw [f.toFun_mk, map_smul]

/-- A homomorphism is determined by its linear maps on the fibres. -/
theorem Hom.toFun_injective {f f' : E.Hom F} (h : ∀ x, f.fiberMap x = f'.fiberMap x) :
    f.toFun = f'.toFun := by
  funext z
  obtain ⟨x, v⟩ := z
  rw [f.toFun_mk, f'.toFun_mk, h]

/-- The identity homomorphism of a `G`-vector bundle. -/
def Hom.id (E : GVectorBundle.{u, v, w} G X) : E.Hom E where
  toFun z := z
  continuous_toFun := continuous_id
  toFun_smul _ _ := rfl
  exists_linearMap_mk _ := ⟨LinearMap.id, fun _ => rfl⟩

/-- The composite of two homomorphisms of `G`-vector bundles. -/
def Hom.comp (f' : F.Hom H) (f : E.Hom F) : E.Hom H where
  toFun z := f'.toFun (f.toFun z)
  continuous_toFun := f'.continuous_toFun.comp f.continuous_toFun
  toFun_smul g z := by rw [f.toFun_smul, f'.toFun_smul]
  exists_linearMap_mk x := ⟨f'.fiberMap x ∘ₗ f.fiberMap x, fun v => by
    rw [f.toFun_mk, f'.toFun_mk, LinearMap.comp_apply]⟩

/-- The zero homomorphism, which sends every point of `E` over `x` to the zero vector of
`F_x`. -/
def Hom.zero (E F : GVectorBundle.{u, v, w} G X) : E.Hom F where
  toFun z := ⟨z.proj, 0⟩
  continuous_toFun := (continuous_zeroSection F).comp (continuous_proj E)
  toFun_smul g z := by rw [smul_mk_zero, proj_smul]
  exists_linearMap_mk _ := ⟨0, fun _ => rfl⟩

/-- The linear maps of a composite are the composites of the linear maps. -/
theorem Hom.fiberMap_comp (f' : F.Hom H) (f : E.Hom F) (x : X) :
    (f'.comp f).fiberMap x = f'.fiberMap x ∘ₗ f.fiberMap x :=
  Hom.fiberMap_eq _ x _ fun v => by
    show f'.toFun (f.toFun ⟨x, v⟩) = _
    rw [f.toFun_mk, f'.toFun_mk, LinearMap.comp_apply]

/-- The linear maps of the zero homomorphism are zero. -/
theorem Hom.fiberMap_zero (x : X) : (Hom.zero E F).fiberMap x = 0 :=
  Hom.fiberMap_eq _ x _ fun _ => rfl

/-- The linear maps on the fibres commute with the action of `G`: if `g` sends `v` in `E_x` to `w`
in `E_{g x}`, then it sends `f_x v` to `f_{g x} w`. -/
theorem Hom.smul_mk_fiberMap (f : E.Hom F) (g : G) (x : X) (v : E.Fiber x)
    (w : E.Fiber (g • x)) (h : g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, w⟩) :
    g • (⟨x, f.fiberMap x v⟩ : TotalSpace ℂ F.Fiber) = ⟨g • x, f.fiberMap (g • x) w⟩ := by
  rw [← f.toFun_mk, ← f.toFun_smul, h, f.toFun_mk]

/-- Non-example: no homomorphism acts on a fibre, read in linear coordinates of the two fibres, by
complex conjugation: a homomorphism is complex linear on the fibres and not only additive. -/
theorem Hom.not_toFun_mk_eq_conj (f : E.Hom F) (x : X) (a : E.Fiber x ≃ₗ[ℂ] ℂ)
    (b : F.Fiber x ≃ₗ[ℂ] ℂ) :
    ¬ ∀ v : E.Fiber x, f.toFun ⟨x, v⟩ = ⟨x, b.symm (starRingEnd ℂ (a v))⟩ := by
  intro h
  have h1 := (f.toFun_mk x (a.symm 1)).symm.trans (h (a.symm 1))
  have h2 := (f.toFun_mk_smul x Complex.I (a.symm 1)).symm.trans (h (Complex.I • a.symm 1))
  have e1 := congrArg b (TotalSpace.mk_inj.1 h1)
  have e2 := congrArg b (TotalSpace.mk_inj.1 h2)
  simp only [LinearEquiv.apply_symm_apply, _root_.map_smul, smul_eq_mul, mul_one, map_one,
    Complex.conj_I] at e1 e2
  rw [e1, mul_one] at e2
  have h3 := congrArg Complex.im e2
  norm_num at h3

end General

section Product

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {a b : ℕ}
  {ρ : Representation ℂ G (Fin a → ℂ)} {hρ : Continuous fun p : G × (Fin a → ℂ) => ρ p.1 p.2}
  {σ : Representation ℂ G (Fin b → ℂ)} {hσ : Continuous fun p : G × (Fin b → ℂ) => σ p.1 p.2}

/-- The homomorphism `(x, v) ↦ (x, A x v)` from the product bundle `X × ℂᵃ` to the
product bundle `X × ℂᵇ`, for linear maps `A x : ℂᵃ → ℂᵇ` that depend continuously on `x` and
satisfy `A (g x) (ρ(g) v) = σ(g) (A x v)`. -/
noncomputable def trivialHom (A : X → (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hA : Continuous fun p : X × (Fin a → ℂ) => A p.1 p.2)
    (hAG : ∀ (g : G) (x : X) (v : Fin a → ℂ), A (g • x) (ρ g v) = σ g (A x v)) :
    (trivial X a ρ hρ).Hom (trivial X b σ hσ) where
  toFun z := ⟨z.proj, A z.proj z.snd⟩
  continuous_toFun :=
    have hz : Continuous fun z : TotalSpace ℂ (trivial X a ρ hρ).Fiber =>
        (z.proj, (z.snd : Fin a → ℂ)) := continuous_induced_dom
    continuous_induced_rng.2 ((continuous_fst.comp hz).prodMk (hA.comp hz))
  toFun_smul g z := congrArg (TotalSpace.mk (g • z.proj)) (hAG g z.proj z.snd)
  exists_linearMap_mk x := ⟨A x, fun _ => rfl⟩

/-- The linear maps of `trivialHom A` on the fibres are the maps `A x`. -/
theorem fiberMap_trivialHom (A : X → (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hA : Continuous fun p : X × (Fin a → ℂ) => A p.1 p.2)
    (hAG : ∀ (g : G) (x : X) (v : Fin a → ℂ), A (g • x) (ρ g v) = σ g (A x v)) (x : X) :
    (trivialHom (hρ := hρ) (hσ := hσ) A hA hAG).fiberMap x = A x :=
  Hom.fiberMap_eq _ x _ fun _ => rfl

end Product

end GVectorBundle

namespace GComplex

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- `d ∘ d = 0` on the fibres: over each point the image of `d : E^i → E^{i+1}` lies in the kernel
of `d : E^{i+1} → E^{i+2}`. -/
theorem range_fiberMap_le_ker (E : GComplex.{u, v, w} G X) (i : ℤ) (x : X) :
    LinearMap.range ((E.d i).fiberMap x) ≤ LinearMap.ker ((E.d (i + 1)).fiberMap x) := by
  rintro _ ⟨v, rfl⟩
  have h := E.d_comp_d i ⟨x, v⟩
  rw [(E.d i).toFun_mk, (E.d (i + 1)).toFun_mk] at h
  exact TotalSpace.mk_inj.1 h

/-- The bundles `E^i` are zero for `|i|` large. -/
theorem exists_forall_subsingleton (E : GComplex.{u, v, w} G X) :
    ∃ N : ℕ, ∀ i : ℤ, N < i.natAbs → ∀ x, Subsingleton ((E.obj i).Fiber x) := by
  obtain ⟨N, hN⟩ := (E.finite_nontrivial.image Int.natAbs).bddAbove
  refine ⟨N, fun i hi x => not_nontrivial_iff_subsingleton.1 fun hx => ?_⟩
  exact absurd (hN (Set.mem_image_of_mem _ (show i ∈ {i | ∃ x, Nontrivial ((E.obj i).Fiber x)}
    from ⟨x, hx⟩))) (not_le.2 hi)

/-- Non-example: a non-zero `G`-vector bundle `L` repeated in every degree, `⋯ → L → L → L → ⋯`,
is not the family of terms of a complex, whatever the maps: infinitely many terms are non-zero. -/
theorem not_exists_obj_eq (L : GVectorBundle.{u, v, w} G X) (hL : ∃ x, Nontrivial (L.Fiber x)) :
    ¬ ∃ E : GComplex.{u, v, w} G X, ∀ i, E.obj i = L := by
  rintro ⟨E, hE⟩
  refine Set.infinite_univ (E.finite_nontrivial.subset fun i _ => ?_)
  show ∃ x, Nontrivial ((E.obj i).Fiber x)
  rw [hE i]
  exact hL

/-- Non-example: in a complex the composite `d ∘ d : E^i → E^{i+2}` is not injective when `E^i`
is not zero. So `⋯ → 0 → L → L → L → 0 → ⋯` with identity maps is not a complex for `L ≠ 0`. -/
theorem not_injective_d_comp_d (E : GComplex.{u, v, w} G X) (i : ℤ)
    (h : ∃ x, Nontrivial ((E.obj i).Fiber x)) :
    ¬ Function.Injective fun z : TotalSpace ℂ (E.obj i).Fiber =>
      (E.d (i + 1)).toFun ((E.d i).toFun z) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : (E.obj i).Fiber x)
  intro hinj
  have h2 := hinj (a₁ := ⟨x, v⟩) (a₂ := ⟨x, 0⟩) (by simp only [E.d_comp_d])
  exact hv (TotalSpace.mk_inj.1 h2)

/-- The complex with the given terms, of which all but finitely many are zero, and with
zero differentials. -/
def ofObj (obj : ℤ → GVectorBundle.{u, v, w} G X)
    (h : {i : ℤ | ∃ x, Nontrivial ((obj i).Fiber x)}.Finite) : GComplex.{u, v, w} G X where
  obj := obj
  d _ := GVectorBundle.Hom.zero _ _
  d_comp_d _ _ := rfl
  finite_nontrivial := h

end General

namespace Koszul

open _root_.Topology.GVectorBundle

/-- The representation of `ℂˣ` on `ℂⁿ` in which `g` acts as multiplication by `gᵏ`. -/
def weightRep (n : ℕ) (k : ℤ) : Representation ℂ ℂˣ (Fin n → ℂ) :=
  ((algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) : ℂ →* Module.End ℂ (Fin n → ℂ)).comp
    (Units.coeHom ℂ)).comp (zpowGroupHom k)

/-- In `weightRep n k` the element `g` multiplies every vector by `gᵏ`. -/
theorem weightRep_apply (n : ℕ) (k : ℤ) (g : ℂˣ) (v : Fin n → ℂ) :
    weightRep n k g v = ((g ^ k : ℂˣ) : ℂ) • v :=
  rfl

/-- The representation `weightRep n k` is continuous. -/
theorem continuous_weightRep (n : ℕ) (k : ℤ) :
    Continuous fun p : ℂˣ × (Fin n → ℂ) => weightRep n k p.1 p.2 :=
  ((Units.continuous_val.comp (continuous_zpow k)).comp continuous_fst).smul continuous_snd

/-- The linear map `ℂᵃ → ℂᵇ` whose matrix has all entries `1`; it is the identity of `ℂ`
for `a = b = 1`, and zero when `a = 0` or `b = 0`. -/
def ones (a b : ℕ) : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
  LinearMap.pi fun _ => ∑ j, LinearMap.proj j

/-- Every coordinate of `ones a b v` is the sum of the coordinates of `v`. -/
theorem ones_apply (a b : ℕ) (v : Fin a → ℂ) (k : Fin b) : ones a b v k = ∑ j, v j := by
  simp only [ones, LinearMap.pi_apply, LinearMap.coe_sum, LinearMap.coe_proj, Finset.sum_apply,
    Function.eval]

/-- Two consecutive maps `x • ones` compose to zero when the first space or the last is zero. -/
theorem smul_ones_smul_ones {a b c : ℕ} (h : a = 0 ∨ c = 0) (x : ℂ) (v : Fin a → ℂ) :
    (x • ones b c) ((x • ones a b) v) = 0 := by
  rcases h with rfl | rfl
  · rw [Subsingleton.elim v 0, map_zero, map_zero]
  · exact Subsingleton.elim _ _

/-- The maps `x • ones` commute with multiplication by `x`. -/
theorem smul_smul_ones (a b : ℕ) (x : ℂ) (v : Fin a → ℂ) :
    x • (x • ones a b) v = (x • ones a b) (x • v) :=
  (map_smul _ x v).symm

/-- The rank of the term of degree `i` of the Koszul complex: `1` for `i = 0, 1`, and `0`
otherwise. -/
def rank (i : ℤ) : ℕ := if i = 0 ∨ i = 1 then 1 else 0

/-- The term of degree `i`: the product bundle `ℂ × ℂ^{rank i}` on the plane, on which
`g` in `ℂˣ` acts by `g (x, v) = (g x, g^{m+i} v)`. -/
noncomputable def term (m i : ℤ) : GVectorBundle.{0, 0, 0} ℂˣ ℂ :=
  trivial ℂ (rank i) (weightRep (rank i) (m + i)) (continuous_weightRep _ _)

/-- The Koszul complex of the plane with its action of `ℂˣ`, twisted by the `m`-th power of
the standard character: `0 → ℂ × ℂ(m) → ℂ × ℂ(m+1) → 0` in degrees `0` and `1`, where `ℂ(k)` is
`ℂ` with `g` acting by `gᵏ`, with differential `d (x, v) = (x, x v)`. -/
noncomputable def koszul (m : ℤ) : GComplex.{0, 0, 0} ℂˣ ℂ where
  obj := term m
  d i := trivialHom (fun x => x • ones (rank i) (rank (i + 1)))
    (continuous_fst.smul ((ones _ _).continuous_of_finiteDimensional.comp continuous_snd))
    fun g x v => by
      simp only [weightRep_apply, LinearMap.smul_apply, map_smul, smul_smul, Units.smul_def,
        smul_eq_mul]
      congr 1
      rw [← add_assoc, zpow_add_one, Units.val_mul]
      ring
  d_comp_d i z := congrArg (TotalSpace.mk z.proj) <| smul_ones_smul_ones
    (by unfold rank; split_ifs <;> omega) z.proj z.snd
  finite_nontrivial := by
    refine (Set.finite_Icc (0 : ℤ) 1).subset fun i hi => ?_
    obtain ⟨x, hx⟩ := hi
    by_contra h
    have h0 : rank i = 0 := by
      unfold rank
      rw [if_neg]
      rintro (rfl | rfl) <;> exact h (by decide)
    have : IsEmpty (Fin (rank i)) := by rw [h0]; infer_instance
    have hs : Subsingleton (Fin (rank i) → ℂ) := inferInstance
    exact not_nontrivial_iff_subsingleton.2 hs hx

/-- The action of `ℂˣ` on the terms of the Koszul complex: `g (x, v) = (g x, g^{m+i} v)`. -/
theorem smul_mk_koszul (m i : ℤ) (g : ℂˣ) (x : ℂ) (v : Fin (rank i) → ℂ) :
    g • (⟨x, v⟩ : TotalSpace ℂ ((koszul m).obj i).Fiber) =
      ⟨(g : ℂ) * x, ((g ^ (m + i) : ℂˣ) : ℂ) • v⟩ :=
  rfl

/-- The terms of degrees `0` and `1` of the Koszul complex are line bundles, and the other terms
are zero. -/
theorem finrank_fiber_koszul (m i : ℤ) (x : ℂ) :
    finrank ℂ (((koszul m).obj i).Fiber x) = if i = 0 ∨ i = 1 then 1 else 0 :=
  finrank_fin_fun ℂ

/-- A vector of `ℂ¹` is zero exactly when its coordinate, the sum of its coordinates, is
zero. -/
theorem sum_eq_zero_iff {a : ℕ} (ha : a = 1) (v : Fin a → ℂ) : ∑ j, v j = 0 ↔ v = 0 := by
  subst ha
  rw [Fin.sum_univ_one, funext_iff, Fin.forall_fin_one]
  rfl

/-- The differential of the Koszul complex is multiplication by the coordinate of the plane:
`d (x, v) = (x, x v)` from the term of degree `0` to the term of degree `1`, where `v` in `ℂ¹` is
read as its coordinate, the sum `∑ j, v j`. -/
theorem d_koszul_mk (m i : ℤ) (x : ℂ) (v : Fin (rank i) → ℂ) :
    ((koszul m).d i).toFun ⟨x, v⟩ = ⟨x, fun _ => x * ∑ j, v j⟩ :=
  congrArg (TotalSpace.mk x) (funext fun k => congrArg (x * ·) (ones_apply _ _ v k))

/-- The differential of the Koszul complex is injective on the fibre of the term of degree `0`
over each `x ≠ 0`, and it is zero on the fibre over `0`. -/
theorem d_koszul_mk_eq_zero_iff (m : ℤ) (x : ℂ) (v : Fin (rank 0) → ℂ) :
    ((koszul m).d 0).toFun ⟨x, v⟩ = ⟨x, 0⟩ ↔ x = 0 ∨ v = 0 := by
  rw [d_koszul_mk, ← sum_eq_zero_iff (by decide) v, ← mul_eq_zero]
  constructor
  · intro h
    exact congrFun (TotalSpace.mk_inj.1 h) ⟨0, by decide⟩
  · intro h
    exact congrArg (TotalSpace.mk x) (funext fun _ => h)

end Koszul

namespace Hom

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {E F H : GComplex.{u, v, w} G X}

/-- The identity morphism of a complex. -/
def id (E : GComplex.{u, v, w} G X) : E.Hom E where
  f _ := GVectorBundle.Hom.id _
  comm _ _ := rfl

/-- The composite of two morphisms of complexes. -/
def comp (f' : F.Hom H) (f : E.Hom F) : E.Hom H where
  f i := (f'.f i).comp (f.f i)
  comm i z := by
    show (f'.f (i + 1)).toFun ((f.f (i + 1)).toFun ((E.d i).toFun z)) =
      (H.d i).toFun ((f'.f i).toFun ((f.f i).toFun z))
    rw [f.comm, f'.comm]

/-- The zero morphism of complexes. -/
def zero (E F : GComplex.{u, v, w} G X) : E.Hom F where
  f _ := GVectorBundle.Hom.zero _ _
  comm i z := by
    show (⟨((E.d i).toFun z).proj, 0⟩ : TotalSpace ℂ (F.obj (i + 1)).Fiber) =
      (F.d i).toFun ⟨z.proj, 0⟩
    rw [GVectorBundle.Hom.toFun_mk_zero, GVectorBundle.Hom.proj_toFun]

/-- A morphism of complexes sends cycles to cycles: if `d z = 0` then `d (f z) = 0`. -/
theorem d_toFun_eq_zero (f : E.Hom F) (i : ℤ) (z : TotalSpace ℂ (E.obj i).Fiber)
    (hz : (E.d i).toFun z = ⟨z.proj, 0⟩) :
    (F.d i).toFun ((f.f i).toFun z) = ⟨z.proj, 0⟩ := by
  rw [← f.comm, hz, GVectorBundle.Hom.toFun_mk_zero]

/-- A morphism of complexes sends boundaries to boundaries: `f (d z)` is `d` of a point of `F^i`
over the same point of `X`. -/
theorem exists_d_toFun_eq (f : E.Hom F) (i : ℤ) (z : TotalSpace ℂ (E.obj i).Fiber) :
    ∃ y : TotalSpace ℂ (F.obj i).Fiber, y.proj = z.proj ∧
      (F.d i).toFun y = (f.f (i + 1)).toFun ((E.d i).toFun z) :=
  ⟨(f.f i).toFun z, GVectorBundle.Hom.proj_toFun _ z, (f.comm i z).symm⟩

/-- On the fibres a morphism of complexes commutes with the differentials. -/
theorem fiberMap_comp_fiberMap (f : E.Hom F) (i : ℤ) (x : X) :
    (f.f (i + 1)).fiberMap x ∘ₗ (E.d i).fiberMap x = (F.d i).fiberMap x ∘ₗ (f.f i).fiberMap x := by
  refine LinearMap.ext fun v => ?_
  have h := f.comm i ⟨x, v⟩
  rw [(E.d i).toFun_mk, (f.f (i + 1)).toFun_mk, (f.f i).toFun_mk, (F.d i).toFun_mk] at h
  exact TotalSpace.mk_inj.1 h

end General

end Hom

namespace Koszul

open _root_.Topology.GVectorBundle

/-- Multiplication by the coordinate of the plane on the term of degree `i`,
`(x, v) ↦ (x, x v)`, a homomorphism from `ℂ × ℂ(m+i)` to `ℂ × ℂ(m+1+i)`. -/
noncomputable def mulCoordTerm (m i : ℤ) : (term m i).Hom (term (m + 1) i) :=
  trivialHom (fun x => x • LinearMap.id) (continuous_fst.smul continuous_snd) fun g x v => by
    simp only [weightRep_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      Units.smul_def, smul_eq_mul]
    congr 1
    rw [add_right_comm, zpow_add_one, Units.val_mul]
    ring

/-- Multiplication by the coordinate of the plane, `(x, v) ↦ (x, x v)` in each degree, a
morphism from the Koszul complex twisted by the `m`-th power of the standard character to the one
twisted by the `(m + 1)`-st power. -/
noncomputable def mulCoord (m : ℤ) : (koszul m).Hom (koszul (m + 1)) where
  f := mulCoordTerm m
  comm _ z := congrArg (TotalSpace.mk z.proj) (smul_smul_ones _ _ z.proj z.snd)

/-- Example: multiplication by the coordinate is a morphism of complexes between Koszul
complexes; in each degree it is `(x, v) ↦ (x, x v)`. -/
theorem mulCoord_f_mk (m i : ℤ) (x : ℂ) (v : Fin (rank i) → ℂ) :
    ((mulCoord m).f i).toFun ⟨x, v⟩ = ⟨x, x • v⟩ :=
  rfl

/-- The unit `2` of `ℂ`. -/
noncomputable def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- Non-example: the identity of `ℂ × ℂ` is not a homomorphism from `ℂ × ℂ(m)` to `ℂ × ℂ(m+1)`: it
is continuous and linear on the fibres, but it does not commute with the action of `ℂˣ`. -/
theorem not_exists_hom_toFun_eq (m : ℤ) : ¬ ∃ f : (term m 0).Hom (term (m + 1) 0),
    ∀ (x : ℂ) (v : Fin (rank 0) → ℂ), f.toFun ⟨x, v⟩ = ⟨x, v⟩ := by
  rintro ⟨f, hf⟩
  have h := f.toFun_smul two ⟨0, fun _ => 1⟩
  have h1 : f.toFun (two • (⟨0, fun _ => 1⟩ : TotalSpace ℂ (term m 0).Fiber)) =
      ⟨(two : ℂ) * 0, ((two ^ (m + 0) : ℂˣ) : ℂ) • fun _ => 1⟩ := hf _ _
  have h2 : two • f.toFun (⟨0, fun _ => 1⟩ : TotalSpace ℂ (term m 0).Fiber) =
      ⟨(two : ℂ) * 0, ((two ^ (m + 1 + 0) : ℂˣ) : ℂ) • fun _ => 1⟩ := by
    rw [hf]
    rfl
  have h3 : ((two ^ (m + 0) : ℂˣ) : ℂ) * 1 = ((two ^ (m + 1 + 0) : ℂˣ) : ℂ) * 1 :=
    congrFun (TotalSpace.mk_inj.1 ((h1.symm.trans h).trans h2)) ⟨0, by decide⟩
  rw [add_zero, add_zero, zpow_add_one, Units.val_mul, mul_one, mul_one] at h3
  have h4 : ((two ^ m : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h5 : (two : ℂ) = 2 := rfl
  rw [h5] at h3
  exact h4 (by linear_combination (-1 : ℂ) * h3)

/-- Non-example: the map of `ℂ × ℂ(m)` to itself that is the identity on the fibre over `0` and
zero on the other fibres is not a homomorphism: it is linear on the fibres and commutes with the
action of `ℂˣ`, but it is not continuous. -/
theorem not_exists_hom_toFun_eq_ite (m : ℤ) : ¬ ∃ f : (term m 0).Hom (term m 0),
    ∀ (x : ℂ) (v : Fin (rank 0) → ℂ), f.toFun ⟨x, v⟩ = ⟨x, if x = 0 then v else 0⟩ := by
  rintro ⟨f, hf⟩
  have hs : Continuous fun x : ℂ => (⟨x, fun _ => 1⟩ : TotalSpace ℂ (term m 0).Fiber) :=
    continuous_induced_rng.2 (continuous_id.prodMk continuous_const)
  have hp : Continuous fun z : TotalSpace ℂ (term m 0).Fiber =>
      (z.proj, (z.snd : Fin (rank 0) → ℂ)) := continuous_induced_dom
  have hc : Continuous fun x : ℂ => if x = 0 then (1 : ℂ) else 0 := by
    refine ((continuous_apply (⟨0, by decide⟩ : Fin (rank 0))).comp
      (continuous_snd.comp (hp.comp (f.continuous_toFun.comp hs)))).congr fun x => ?_
    have hx1 : f.toFun ⟨x, fun _ => 1⟩ =
        ⟨x, if x = 0 then (fun _ => 1 : Fin (rank 0) → ℂ) else 0⟩ := hf x _
    show ((f.toFun ⟨x, fun _ => 1⟩).snd : Fin (rank 0) → ℂ) ⟨0, by decide⟩ =
      if x = 0 then 1 else 0
    by_cases hx : x = 0
    · rw [if_pos hx]
      exact congrFun (congrArg (fun z : TotalSpace ℂ (term m 0).Fiber =>
        (z.snd : Fin (rank 0) → ℂ)) (hx1.trans (congrArg (TotalSpace.mk x) (if_pos hx))))
        ⟨0, by decide⟩
    · rw [if_neg hx]
      exact congrFun (congrArg (fun z : TotalSpace ℂ (term m 0).Fiber =>
        (z.snd : Fin (rank 0) → ℂ)) (hx1.trans (congrArg (TotalSpace.mk x) (if_neg hx))))
        ⟨0, by decide⟩
  have h0 := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc continuous_const
    fun x hx => if_neg hx) 0
  simp only [if_true] at h0
  exact one_ne_zero h0

/-- Every morphism of complexes from the terms of the Koszul complex with zero differentials to
the Koszul complex is zero in degree `0` over each `x ≠ 0`: there `x · f(v) = d (f v) = f (0) = 0`.
So homomorphisms `f : E^i → F^i` that do not commute with the differentials are not morphisms of
complexes. -/
theorem toFun_mk_eq_zero_of_ofObj (m : ℤ)
    (f : (ofObj (koszul m).obj (koszul m).finite_nontrivial).Hom (koszul m)) {x : ℂ} (hx : x ≠ 0)
    (v : Fin (rank 0) → ℂ) : (f.f 0).toFun ⟨x, v⟩ = ⟨x, 0⟩ := by
  have h := f.comm 0 ⟨x, v⟩
  have h0 : (f.f 0).toFun ⟨x, v⟩ = ⟨x, (f.f 0).fiberMap x v⟩ := (f.f 0).toFun_mk x v
  have h1 : ((koszul m).d 0).toFun ⟨x, (f.f 0).fiberMap x v⟩ = ⟨x, 0⟩ :=
    (congrArg ((koszul m).d 0).toFun h0).symm.trans
      (h.symm.trans ((f.f (0 + 1)).toFun_mk_zero x))
  exact h0.trans (congrArg (TotalSpace.mk x)
    (((d_koszul_mk_eq_zero_iff m x _).1 h1).resolve_left hx))

/-- Non-example: the identity maps of the terms of the Koszul complex are not a morphism of
complexes from these terms with zero differentials to the Koszul complex. -/
theorem not_exists_hom_ofObj_koszul (m : ℤ) :
    ¬ ∃ f : (ofObj (koszul m).obj (koszul m).finite_nontrivial).Hom (koszul m),
      ∀ z, (f.f 0).toFun z = z := by
  rintro ⟨f, hf⟩
  have h := toFun_mk_eq_zero_of_ofObj m f one_ne_zero fun _ => 1
  rw [hf] at h
  exact one_ne_zero (congrFun (TotalSpace.mk_inj.1 h) ⟨0, by decide⟩)

end Koszul

end GComplex

end Topology
