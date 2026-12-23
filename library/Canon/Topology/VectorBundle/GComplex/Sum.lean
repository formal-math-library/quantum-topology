/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/FiberBundle/Constructions.lean
  Copyright (c) 2022 Nicolò Cavalleri. Authors: Nicolò Cavalleri, Sébastien Gouëzel, Heather Macbeth, Floris van Doorn
-/
import Canon.Topology.VectorBundle.GComplex.Acyclic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Direct sums of `G`-vector bundles and of complexes of `G`-vector bundles

The direct sum `E ⊕ F` of two `G`-vector bundles on `X` has the fibres `E_x × F_x`; its total
space is the fibre product of the total spaces of `E` and `F` over `X`, with the topology and the
action of `G` that it has as a subspace of their product. Homomorphisms and complexes are added
term by term.
-/

open Bundle

namespace Topology

universe u v w

namespace GVectorBundle

section TotalSpace

variable {X : Type v} {E₁ E₂ : X → Type w}

/-- The component in `E₁` of a point of the total space of the family `E₁ x × E₂ x`. -/
def sumFst (z : TotalSpace ℂ fun x => E₁ x × E₂ x) : TotalSpace ℂ E₁ :=
  ⟨z.proj, z.snd.1⟩

/-- The component in `E₂` of a point of the total space of the family `E₁ x × E₂ x`. -/
def sumSnd (z : TotalSpace ℂ fun x => E₁ x × E₂ x) : TotalSpace ℂ E₂ :=
  ⟨z.proj, z.snd.2⟩

/-- The point of the total space of the family `E₁ x × E₂ x` with the components `a` and
`b`, two points that lie over the same point of `X`. -/
def sumMk (a : TotalSpace ℂ E₁) (b : TotalSpace ℂ E₂) (h : a.proj = b.proj) :
    TotalSpace ℂ fun x => E₁ x × E₂ x :=
  ⟨a.proj, (a.snd, h ▸ b.snd)⟩

/-- The component in `E₁` of `sumMk a b h` is `a`. -/
theorem sumFst_sumMk (a : TotalSpace ℂ E₁) (b : TotalSpace ℂ E₂) (h : a.proj = b.proj) :
    sumFst (sumMk a b h) = a :=
  rfl

/-- The component in `E₂` of `sumMk a b h` is `b`. -/
theorem sumSnd_sumMk (a : TotalSpace ℂ E₁) (b : TotalSpace ℂ E₂) (h : a.proj = b.proj) :
    sumSnd (sumMk a b h) = b := by
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  obtain rfl : x = y := h
  rfl

/-- The point `sumMk a b h` lies over the same point of `X` as `a`. -/
theorem proj_sumMk (a : TotalSpace ℂ E₁) (b : TotalSpace ℂ E₂) (h : a.proj = b.proj) :
    (sumMk a b h).proj = a.proj :=
  rfl

/-- A point of the total space of the family `E₁ x × E₂ x` is determined by its components. -/
theorem sum_ext {z z' : TotalSpace ℂ fun x => E₁ x × E₂ x} (h₁ : sumFst z = sumFst z')
    (h₂ : sumSnd z = sumSnd z') : z = z' := by
  obtain ⟨x, v, w⟩ := z
  obtain ⟨x', v', w'⟩ := z'
  obtain rfl : x = x' := congrArg TotalSpace.proj h₁
  have hv : v = v' := TotalSpace.mk_inj.1 h₁
  have hw : w = w' := TotalSpace.mk_inj.1 h₂
  rw [hv, hw]

end TotalSpace

section Trivialization

variable {X : Type v} {E₁ E₂ : X → Type w}
  [TopologicalSpace (TotalSpace ℂ E₁)] [TopologicalSpace (TotalSpace ℂ E₂)]

/-- The topology of the total space of the family `E₁ x × E₂ x`, induced from the product
of the total spaces of `E₁` and `E₂` by the map `z ↦ (sumFst z, sumSnd z)`. -/
abbrev sumTopologicalSpace (E₁ E₂ : X → Type w) [TopologicalSpace (TotalSpace ℂ E₁)]
    [TopologicalSpace (TotalSpace ℂ E₂)] : TopologicalSpace (TotalSpace ℂ fun x => E₁ x × E₂ x) :=
  TopologicalSpace.induced (fun z => (sumFst z, sumSnd z)) inferInstance

attribute [local instance] sumTopologicalSpace

/-- The component in `E₁` is a continuous function of the point. -/
theorem continuous_sumFst :
    Continuous (sumFst : (TotalSpace ℂ fun x => E₁ x × E₂ x) → TotalSpace ℂ E₁) :=
  continuous_fst.comp (continuous_induced_dom (f := fun z => (sumFst z, sumSnd z)))

/-- The component in `E₂` is a continuous function of the point. -/
theorem continuous_sumSnd :
    Continuous (sumSnd : (TotalSpace ℂ fun x => E₁ x × E₂ x) → TotalSpace ℂ E₂) :=
  continuous_snd.comp (continuous_induced_dom (f := fun z => (sumFst z, sumSnd z)))

/-- A map to the total space of the family `E₁ x × E₂ x` is continuous when its two components
are. -/
theorem continuous_sum_rng {Y : Type*} [TopologicalSpace Y]
    {f : Y → TotalSpace ℂ fun x => E₁ x × E₂ x} (h₁ : Continuous fun y => sumFst (f y))
    (h₂ : Continuous fun y => sumSnd (f y)) : Continuous f :=
  continuous_induced_rng.2 (h₁.prodMk h₂)

/-- A map to the total space of the family `E₁ x × E₂ x` is continuous on a set when its two
components are. -/
theorem continuousOn_sum_rng {Y : Type*} [TopologicalSpace Y]
    {f : Y → TotalSpace ℂ fun x => E₁ x × E₂ x} {s : Set Y}
    (h₁ : ContinuousOn (fun y => sumFst (f y)) s) (h₂ : ContinuousOn (fun y => sumSnd (f y)) s) :
    ContinuousOn f s :=
  (Topology.IsInducing.continuousOn_iff ⟨rfl⟩).2 (h₁.prodMk h₂)

/-- The continuous linear equivalence of `ℂⁿ × ℂᵐ` with `ℂ^(n+m)` that places the
coordinates of the second vector after those of the first. -/
noncomputable def appendEquiv (n m : ℕ) : ((Fin n → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (n + m) → ℂ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)).toContinuousLinearEquiv

variable [TopologicalSpace X] [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)] {n m : ℕ}
  (e₁ : Trivialization (Fin n → ℂ) (π ℂ E₁)) (e₂ : Trivialization (Fin m → ℂ) (π ℂ E₂))

open Classical in
/-- The inverse of the trivialization `sumTrivialization e₁ e₂`. -/
noncomputable def sumTrivializationSymm (p : X × (Fin (n + m) → ℂ)) :
    TotalSpace ℂ fun x => E₁ x × E₂ x :=
  if h : p.1 ∈ e₁.baseSet ∩ e₂.baseSet then
    sumMk (e₁.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).1))
      (e₂.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).2))
      ((e₁.proj_symm_apply' h.1).trans (e₂.proj_symm_apply' h.2).symm)
  else ⟨p.1, 0⟩

variable {e₁ e₂}

/-- The component in `E₁` of the inverse of `sumTrivialization e₁ e₂`, over the base set. -/
theorem sumFst_sumTrivializationSymm {p : X × (Fin (n + m) → ℂ)}
    (h : p.1 ∈ e₁.baseSet ∩ e₂.baseSet) : sumFst (sumTrivializationSymm e₁ e₂ p) =
      e₁.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).1) := by
  rw [sumTrivializationSymm, dif_pos h, sumFst_sumMk]

/-- The component in `E₂` of the inverse of `sumTrivialization e₁ e₂`, over the base set. -/
theorem sumSnd_sumTrivializationSymm {p : X × (Fin (n + m) → ℂ)}
    (h : p.1 ∈ e₁.baseSet ∩ e₂.baseSet) : sumSnd (sumTrivializationSymm e₁ e₂ p) =
      e₂.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).2) := by
  rw [sumTrivializationSymm, dif_pos h, sumSnd_sumMk]

variable (e₁ e₂)

/-- From trivializations of `E₁` and of `E₂` with the fibres `ℂⁿ` and `ℂᵐ`, the
trivialization of the family `E₁ x × E₂ x` with the fibre `ℂ^(n+m)`, over the intersection of
their base sets. -/
noncomputable def sumTrivialization :
    Trivialization (Fin (n + m) → ℂ) (π ℂ fun x => E₁ x × E₂ x) where
  toFun z := (z.proj, appendEquiv n m ((e₁ (sumFst z)).2, (e₂ (sumSnd z)).2))
  invFun := sumTrivializationSymm e₁ e₂
  source := π ℂ (fun x => E₁ x × E₂ x) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)
  target := (e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' p h := by
    have h1 := congrArg TotalSpace.proj (sumFst_sumTrivializationSymm h.1)
    rw [e₁.proj_symm_apply' h.1.1] at h1
    show (sumTrivializationSymm e₁ e₂ p).proj ∈ e₁.baseSet ∩ e₂.baseSet
    rw [show (sumTrivializationSymm e₁ e₂ p).proj = p.1 from h1]
    exact h.1
  left_inv' z h := by
    have h1 : sumFst z ∈ e₁.source := e₁.mem_source.2 h.1
    have h2 : sumSnd z ∈ e₂.source := e₂.mem_source.2 h.2
    have h' : (z.proj, appendEquiv n m ((e₁ (sumFst z)).2, (e₂ (sumSnd z)).2)).1 ∈
        e₁.baseSet ∩ e₂.baseSet := h
    refine sum_ext ?_ ?_
    · rw [sumFst_sumTrivializationSymm h', ContinuousLinearEquiv.symm_apply_apply]
      exact e₁.symm_apply_mk_proj h1
    · rw [sumSnd_sumTrivializationSymm h', ContinuousLinearEquiv.symm_apply_apply]
      exact e₂.symm_apply_mk_proj h2
  right_inv' p h := by
    obtain ⟨x, y⟩ := p
    have hx : x ∈ e₁.baseSet ∩ e₂.baseSet := h.1
    have h1 := sumFst_sumTrivializationSymm (p := (x, y)) hx
    have h2 := sumSnd_sumTrivializationSymm (p := (x, y)) hx
    have hp : (sumTrivializationSymm e₁ e₂ (x, y)).proj = x :=
      (congrArg TotalSpace.proj h1).trans (e₁.proj_symm_apply' hx.1)
    refine Prod.ext hp ?_
    show appendEquiv n m ((e₁ (sumFst (sumTrivializationSymm e₁ e₂ (x, y)))).2,
      (e₂ (sumSnd (sumTrivializationSymm e₁ e₂ (x, y)))).2) = y
    rw [h1, h2, e₁.apply_symm_apply' hx.1, e₂.apply_symm_apply' hx.2, Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply]
  open_source := by
    have h : IsOpen ((fun z : TotalSpace ℂ fun x => E₁ x × E₂ x => (sumFst z, sumSnd z)) ⁻¹'
        e₁.source ×ˢ e₂.source) :=
      (e₁.open_source.prod e₂.open_source).preimage continuous_induced_dom
    convert h using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, e₁.mem_source, e₂.mem_source]
    rfl
  open_target := (e₁.open_baseSet.inter e₂.open_baseSet).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun z : TotalSpace ℂ fun x => E₁ x × E₂ x => e₁ (sumFst z))
        (π ℂ (fun x => E₁ x × E₂ x) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) :=
      e₁.continuousOn_toFun.comp continuous_sumFst.continuousOn fun z hz => e₁.mem_source.2 hz.1
    have h2 : ContinuousOn (fun z : TotalSpace ℂ fun x => E₁ x × E₂ x => e₂ (sumSnd z))
        (π ℂ (fun x => E₁ x × E₂ x) ⁻¹' (e₁.baseSet ∩ e₂.baseSet)) :=
      e₂.continuousOn_toFun.comp continuous_sumSnd.continuousOn fun z hz => e₂.mem_source.2 hz.2
    refine ((continuous_fst.comp_continuousOn h1).prodMk
      ((appendEquiv n m).continuous.comp_continuousOn ((continuous_snd.comp_continuousOn h1).prodMk
        (continuous_snd.comp_continuousOn h2)))).congr fun z hz => ?_
    exact Prod.ext (e₁.coe_fst' (x := sumFst z) hz.1).symm rfl
  continuousOn_invFun := by
    refine continuousOn_sum_rng ?_ ?_
    · refine ContinuousOn.congr (f := fun p : X × (Fin (n + m) → ℂ) =>
        e₁.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).1)) ?_
        fun p hp => sumFst_sumTrivializationSymm hp.1
      exact e₁.toOpenPartialHomeomorph.continuousOn_symm.comp (continuous_fst.prodMk
        (continuous_fst.comp ((appendEquiv n m).symm.continuous.comp continuous_snd))).continuousOn
        fun p hp => e₁.mem_target.2 hp.1.1
    · refine ContinuousOn.congr (f := fun p : X × (Fin (n + m) → ℂ) =>
        e₂.toOpenPartialHomeomorph.symm (p.1, ((appendEquiv n m).symm p.2).2)) ?_
        fun p hp => sumSnd_sumTrivializationSymm hp.1
      exact e₂.toOpenPartialHomeomorph.continuousOn_symm.comp (continuous_fst.prodMk
        (continuous_snd.comp ((appendEquiv n m).symm.continuous.comp continuous_snd))).continuousOn
        fun p hp => e₂.mem_target.2 hp.1.2
  baseSet := e₁.baseSet ∩ e₂.baseSet
  open_baseSet := e₁.open_baseSet.inter e₂.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

end Trivialization

section Sum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

attribute [local instance] sumTopologicalSpace

/-- The action of `G` moves two points that lie over the same point of `X` to points that lie
over the same point. -/
theorem proj_smul_eq (E F : GVectorBundle.{u, v, w} G X) (g : G) {a : TotalSpace ℂ E.Fiber}
    {b : TotalSpace ℂ F.Fiber} (h : a.proj = b.proj) : (g • a).proj = (g • b).proj := by
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  obtain rfl : x = y := h
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  obtain ⟨L', hL'⟩ := F.exists_linearMap_smul_mk g x
  rw [hL, hL']

/-- The action of `G` on the total space of `E ⊕ F`, by the actions on `E` and on `F`. -/
def sumSMul (E F : GVectorBundle.{u, v, w} G X) (g : G)
    (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    TotalSpace ℂ fun x => E.Fiber x × F.Fiber x :=
  sumMk (g • sumFst z) (g • sumSnd z) (proj_smul_eq E F g rfl)

/-- The component in `E` of `g z` is `g` applied to the component of `z`. -/
theorem sumFst_sumSMul (E F : GVectorBundle.{u, v, w} G X) (g : G)
    (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    sumFst (sumSMul E F g z) = g • sumFst z :=
  rfl

/-- The component in `F` of `g z` is `g` applied to the component of `z`. -/
theorem sumSnd_sumSMul (E F : GVectorBundle.{u, v, w} G X) (g : G)
    (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    sumSnd (sumSMul E F g z) = g • sumSnd z :=
  sumSnd_sumMk _ _ _

/-- The direct sum `E ⊕ F` of two `G`-vector bundles on `X`. Its fibre over `x` is
`E_x × F_x`; its total space, the set of the pairs of a point of `E` and a point of `F` over the
same point of `X`, has the topology of a subspace of `E × F`; and `g` acts by
`g (x, (v, w)) = (g x, (g v, g w))`. -/
def sum (E F : GVectorBundle.{u, v, w} G X) : GVectorBundle.{u, v, w} G X where
  Fiber x := E.Fiber x × F.Fiber x
  topologicalSpace := sumTopologicalSpace E.Fiber F.Fiber
  mulAction :=
    { smul := sumSMul E F
      one_smul := fun z => sum_ext ((sumFst_sumSMul E F 1 z).trans (one_smul G _))
        ((sumSnd_sumSMul E F 1 z).trans (one_smul G _))
      mul_smul := fun g h z => sum_ext
        (((sumFst_sumSMul E F (g * h) z).trans (mul_smul g h _)).trans
          ((sumFst_sumSMul E F g _).trans
            (congrArg (g • ·) (sumFst_sumSMul E F h z))).symm)
        (((sumSnd_sumSMul E F (g * h) z).trans (mul_smul g h _)).trans
          ((sumSnd_sumSMul E F g _).trans
            (congrArg (g • ·) (sumSnd_sumSMul E F h z))).symm) }
  continuousSMul :=
    @ContinuousSMul.mk G (TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) ⟨sumSMul E F⟩ _ _ <|
      continuous_sum_rng (continuous_fst.smul (continuous_sumFst.comp continuous_snd))
        ((continuous_fst.smul (continuous_sumSnd.comp continuous_snd)).congr
          fun p => (sumSnd_sumSMul E F p.1 p.2).symm)
  exists_linearMap_smul_mk g x := by
    obtain ⟨L₁, h₁⟩ := E.exists_linearMap_smul_mk g x
    obtain ⟨L₂, h₂⟩ := F.exists_linearMap_smul_mk g x
    exact ⟨L₁.prodMap L₂, fun v => sum_ext (z := sumSMul E F g ⟨x, v⟩)
      ((sumFst_sumSMul E F g _).trans (h₁ v.1)) ((sumSnd_sumSMul E F g _).trans (h₂ v.2))⟩
  exists_trivialization x := by
    obtain ⟨n, e₁, hx₁, hl₁⟩ := E.exists_trivialization x
    obtain ⟨m, e₂, hx₂, hl₂⟩ := F.exists_trivialization x
    refine ⟨n + m, sumTrivialization e₁ e₂, ⟨hx₁, hx₂⟩, fun y hy => ⟨fun v v' => ?_, fun c v => ?_⟩⟩
    · show appendEquiv n m ((e₁ ⟨y, v.1 + v'.1⟩).2, (e₂ ⟨y, v.2 + v'.2⟩).2) =
        appendEquiv n m ((e₁ ⟨y, v.1⟩).2, (e₂ ⟨y, v.2⟩).2) +
          appendEquiv n m ((e₁ ⟨y, v'.1⟩).2, (e₂ ⟨y, v'.2⟩).2)
      rw [(hl₁ y hy.1).map_add, (hl₂ y hy.2).map_add, ← map_add, Prod.mk_add_mk]
    · show appendEquiv n m ((e₁ ⟨y, c • v.1⟩).2, (e₂ ⟨y, c • v.2⟩).2) =
        c • appendEquiv n m ((e₁ ⟨y, v.1⟩).2, (e₂ ⟨y, v.2⟩).2)
      rw [(hl₁ y hy.1).map_smul, (hl₂ y hy.2).map_smul, ← map_smul, Prod.smul_mk]

namespace Hom

variable {E E' F F' : GVectorBundle.{u, v, w} G X}

/-- Two homomorphisms map two points that lie over the same point of `X` to points that lie over
the same point. -/
theorem proj_toFun_eq (f : E.Hom E') (f' : F.Hom F') {a : TotalSpace ℂ E.Fiber}
    {b : TotalSpace ℂ F.Fiber} (h : a.proj = b.proj) : (f.toFun a).proj = (f'.toFun b).proj := by
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  obtain rfl : x = y := h
  obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
  obtain ⟨L', hL'⟩ := f'.exists_linearMap_mk x
  rw [hL, hL']

/-- The map of total spaces of the direct sum of two homomorphisms. -/
def sumFun (f : E.Hom E') (f' : F.Hom F') (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    TotalSpace ℂ fun x => E'.Fiber x × F'.Fiber x :=
  sumMk (f.toFun (sumFst z)) (f'.toFun (sumSnd z)) (proj_toFun_eq f f' rfl)

/-- The component in `E'` of `(f ⊕ f') z` is `f` applied to the component of `z` in `E`. -/
theorem sumFst_sumFun (f : E.Hom E') (f' : F.Hom F')
    (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    sumFst (sumFun f f' z) = f.toFun (sumFst z) :=
  rfl

/-- The component in `F'` of `(f ⊕ f') z` is `f'` applied to the component of `z` in `F`. -/
theorem sumSnd_sumFun (f : E.Hom E') (f' : F.Hom F')
    (z : TotalSpace ℂ fun x => E.Fiber x × F.Fiber x) :
    sumSnd (sumFun f f' z) = f'.toFun (sumSnd z) :=
  sumSnd_sumMk _ _ _

/-- The direct sum `f ⊕ f' : E ⊕ F → E' ⊕ F'` of two homomorphisms of `G`-vector bundles,
which is `f` on the points of `E` and `f'` on the points of `F`. -/
def sum (f : E.Hom E') (f' : F.Hom F') : (E.sum F).Hom (E'.sum F') where
  toFun := sumFun f f'
  continuous_toFun := continuous_sum_rng (f.continuous_toFun.comp continuous_sumFst)
    ((f'.continuous_toFun.comp continuous_sumSnd).congr fun z => (sumSnd_sumFun f f' z).symm)
  toFun_smul g z := sum_ext
    (((congrArg f.toFun (sumFst_sumSMul E F g z)).trans (f.toFun_smul g _)).trans
      (sumFst_sumSMul E' F' g (sumFun f f' z)).symm)
    ((((sumSnd_sumFun f f' _).trans (congrArg f'.toFun (sumSnd_sumSMul E F g z))).trans
      (f'.toFun_smul g _)).trans
        ((sumSnd_sumSMul E' F' g (sumFun f f' z)).trans
          (congrArg (g • ·) (sumSnd_sumFun f f' z))).symm)
  exists_linearMap_mk x := by
    obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
    obtain ⟨L', hL'⟩ := f'.exists_linearMap_mk x
    exact ⟨L.prodMap L', fun v => sum_ext (z := sumFun f f' ⟨x, v⟩) (hL v.1)
      ((sumSnd_sumFun f f' _).trans (hL' v.2))⟩

/-- A homomorphism maps each point to a point over the same point of `X`. -/
theorem proj_toFun_self (f : E.Hom E') (z : TotalSpace ℂ E.Fiber) : (f.toFun z).proj = z.proj := by
  obtain ⟨x, v⟩ := z
  obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
  rw [hL]

/-- A homomorphism maps the zero vector over `x` to the zero vector over `x`. -/
theorem toFun_zero (f : E.Hom E') (x : X) : f.toFun (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) = ⟨x, 0⟩ := by
  obtain ⟨L, hL⟩ := f.exists_linearMap_mk x
  rw [hL, map_zero]

end Hom

/-- The homomorphism `(E ⊕ F) ⊕ H → E ⊕ (F ⊕ H)` that sends `(x, ((u, v), w))` to
`(x, (u, (v, w)))`. -/
def sumAssoc (E F H : GVectorBundle.{u, v, w} G X) : ((E.sum F).sum H).Hom (E.sum (F.sum H)) where
  toFun z := ⟨z.proj, (z.snd.1.1, z.snd.1.2, z.snd.2)⟩
  continuous_toFun := by
    have h₁ : Continuous fun z : TotalSpace ℂ ((E.sum F).sum H).Fiber =>
        (sumFst (sumFst z) : TotalSpace ℂ E.Fiber) := continuous_sumFst.comp continuous_sumFst
    have h₂ : Continuous fun z : TotalSpace ℂ ((E.sum F).sum H).Fiber =>
        (sumSnd (sumFst z) : TotalSpace ℂ F.Fiber) := continuous_sumSnd.comp continuous_sumFst
    have h₃ : Continuous fun z : TotalSpace ℂ ((E.sum F).sum H).Fiber =>
        (sumSnd z : TotalSpace ℂ H.Fiber) := continuous_sumSnd
    exact continuous_sum_rng h₁ (continuous_sum_rng h₂ h₃)
  toFun_smul g z := by
    have h₂ : (sumSnd (sumFst (sumSMul (E.sum F) H g z)) : TotalSpace ℂ F.Fiber) =
        g • sumSnd (sumFst z) := sumSnd_sumSMul E F g (sumFst z)
    have h₃ : (sumSnd (sumSMul (E.sum F) H g z) : TotalSpace ℂ H.Fiber) = g • sumSnd z :=
      sumSnd_sumSMul (E.sum F) H g z
    have h := sumSnd_sumSMul E (F.sum H) g ⟨z.proj, (z.snd.1.1, z.snd.1.2, z.snd.2)⟩
    refine sum_ext rfl (sum_ext ?_ ?_)
    · exact h₂.trans (congrArg sumFst h).symm
    · exact h₃.trans ((congrArg sumSnd h).trans (sumSnd_sumSMul F H g _)).symm
  exists_linearMap_mk x :=
    ⟨(LinearEquiv.prodAssoc ℂ (E.Fiber x) (F.Fiber x) (H.Fiber x)).toLinearMap, fun _ => rfl⟩

/-- The homomorphism `E ⊕ (F ⊕ H) → (E ⊕ F) ⊕ H` that sends `(x, (u, (v, w)))` to
`(x, ((u, v), w))`. -/
def sumAssocSymm (E F H : GVectorBundle.{u, v, w} G X) :
    (E.sum (F.sum H)).Hom ((E.sum F).sum H) where
  toFun z := ⟨z.proj, ((z.snd.1, z.snd.2.1), z.snd.2.2)⟩
  continuous_toFun := by
    have h₁ : Continuous fun z : TotalSpace ℂ (E.sum (F.sum H)).Fiber =>
        (sumFst z : TotalSpace ℂ E.Fiber) := continuous_sumFst
    have h₂ : Continuous fun z : TotalSpace ℂ (E.sum (F.sum H)).Fiber =>
        (sumFst (sumSnd z) : TotalSpace ℂ F.Fiber) := continuous_sumFst.comp continuous_sumSnd
    have h₃ : Continuous fun z : TotalSpace ℂ (E.sum (F.sum H)).Fiber =>
        (sumSnd (sumSnd z) : TotalSpace ℂ H.Fiber) := continuous_sumSnd.comp continuous_sumSnd
    exact continuous_sum_rng (continuous_sum_rng h₁ h₂) h₃
  toFun_smul g z := by
    have h := sumSnd_sumSMul E (F.sum H) g z
    have h₂ : (sumSnd (sumFst (sumSMul (E.sum F) H g ⟨z.proj, ((z.snd.1, z.snd.2.1), z.snd.2.2)⟩)) :
        TotalSpace ℂ F.Fiber) = g • sumFst (sumSnd z) :=
      sumSnd_sumSMul E F g ⟨z.proj, (z.snd.1, z.snd.2.1)⟩
    have h₃ : (sumSnd (sumSMul (E.sum F) H g ⟨z.proj, ((z.snd.1, z.snd.2.1), z.snd.2.2)⟩) :
        TotalSpace ℂ H.Fiber) = g • sumSnd (sumSnd z) :=
      sumSnd_sumSMul (E.sum F) H g ⟨z.proj, ((z.snd.1, z.snd.2.1), z.snd.2.2)⟩
    refine sum_ext (sum_ext rfl ?_) ?_
    · exact (congrArg sumFst h).trans h₂.symm
    · exact ((congrArg sumSnd h).trans (sumSnd_sumSMul F H g (sumSnd z))).trans h₃.symm
  exists_linearMap_mk x :=
    ⟨(LinearEquiv.prodAssoc ℂ (E.Fiber x) (F.Fiber x) (H.Fiber x)).symm.toLinearMap, fun _ => rfl⟩

end Sum

end GVectorBundle

namespace GComplex

open GVectorBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The direct sum `E^• ⊕ F^•` of two complexes of `G`-vector bundles on `X`: its terms
are the direct sums `E^i ⊕ F^i`, and its differential is `d ⊕ d`. -/
def sum (E F : GComplex.{u, v, w} G X) : GComplex.{u, v, w} G X where
  obj i := (E.obj i).sum (F.obj i)
  d i := (E.d i).sum (F.d i)
  d_comp_d i z :=
    sum_ext (z := Hom.sumFun (E.d (i + 1)) (F.d (i + 1)) (Hom.sumFun (E.d i) (F.d i) z))
      (E.d_comp_d i (sumFst z))
      ((Hom.sumSnd_sumFun _ _ _).trans
        ((congrArg (F.d (i + 1)).toFun (Hom.sumSnd_sumFun _ _ z)).trans (F.d_comp_d i (sumSnd z))))
  finite_nontrivial := by
    refine (E.finite_nontrivial.union F.finite_nontrivial).subset ?_
    rintro i ⟨x, hx⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    have h₁ : Subsingleton ((E.obj i).Fiber x) :=
      not_nontrivial_iff_subsingleton.1 fun hn => h.1 ⟨x, hn⟩
    have h₂ : Subsingleton ((F.obj i).Fiber x) :=
      not_nontrivial_iff_subsingleton.1 fun hn => h.2 ⟨x, hn⟩
    exact not_nontrivial_iff_subsingleton.2
      (inferInstanceAs (Subsingleton ((E.obj i).Fiber x × (F.obj i).Fiber x))) hx

/-- The direct sum `f ⊕ k : E^• ⊕ F^• → E'^• ⊕ F'^•` of two morphisms of complexes, which
is `f^i ⊕ k^i` in each degree. -/
def Hom.sum {E E' F F' : GComplex.{u, v, w} G X} (f : E.Hom E') (k : F.Hom F') :
    (E.sum F).Hom (E'.sum F') where
  f i := (f.f i).sum (k.f i)
  comm i z :=
    sum_ext (z := Hom.sumFun (f.f (i + 1)) (k.f (i + 1)) (Hom.sumFun (E.d i) (F.d i) z))
      (f.comm i (sumFst z))
      (((Hom.sumSnd_sumFun _ _ _).trans
        (congrArg (k.f (i + 1)).toFun (Hom.sumSnd_sumFun _ _ z))).trans
          ((k.comm i (sumSnd z)).trans ((Hom.sumSnd_sumFun _ _ _).trans
            (congrArg (F'.d i).toFun (Hom.sumSnd_sumFun _ _ z))).symm))

/-- The fibres of a complex over `x` form an exact complex exactly when each point over `x` that
`d` sends to zero is the image under `d` of a point over `x`. -/
theorem isExactAt_iff_exists (E : GComplex.{u, v, w} G X) (x : X) :
    E.IsExactAt x ↔ ∀ (i : ℤ) (z : TotalSpace ℂ (E.obj (i + 1)).Fiber), z.proj = x →
      (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩ →
        ∃ y : TotalSpace ℂ (E.obj i).Fiber, y.proj = x ∧ (E.d i).toFun y = z := by
  constructor
  · intro h i z hx hz
    have hmem : z ∈ {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
        z.proj = x ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} := ⟨hx, hz⟩
    rw [h i] at hmem
    exact hmem
  · intro h i
    refine Set.Subset.antisymm (fun z hz => h i z hz.1 hz.2) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨((E.d i).proj_toFun_self y).trans hy, ?_⟩
    rw [E.d_comp_d, (E.d i).proj_toFun_self]

/-- The fibres of `E^• ⊕ F^•` over `x` form an exact complex exactly when those of `E^•` and
those of `F^•` do. -/
theorem isExactAt_sum_iff (E F : GComplex.{u, v, w} G X) (x : X) :
    (E.sum F).IsExactAt x ↔ E.IsExactAt x ∧ F.IsExactAt x := by
  simp only [isExactAt_iff_exists]
  refine ⟨fun h => ⟨fun i z hx hz => ?_, fun i z hx hz => ?_⟩, fun h i z hx hz => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := h i (sumMk z ⟨z.proj, 0⟩ rfl) hx
      (sum_ext (z := Hom.sumFun (E.d (i + 1)) (F.d (i + 1)) (sumMk z ⟨z.proj, 0⟩ rfl)) hz
        ((Hom.sumSnd_sumFun _ _ _).trans ((congrArg (F.d (i + 1)).toFun
          (sumSnd_sumMk z ⟨z.proj, 0⟩ rfl)).trans ((F.d (i + 1)).toFun_zero z.proj))))
    exact ⟨sumFst y, hy, congrArg sumFst hyz⟩
  · obtain ⟨y, hy, hyz⟩ := h i (sumMk ⟨z.proj, 0⟩ z rfl) hx
      (sum_ext (z := Hom.sumFun (E.d (i + 1)) (F.d (i + 1)) (sumMk ⟨z.proj, 0⟩ z rfl))
        ((E.d (i + 1)).toFun_zero z.proj)
        ((Hom.sumSnd_sumFun _ _ _).trans ((congrArg (F.d (i + 1)).toFun
          (sumSnd_sumMk ⟨z.proj, 0⟩ z rfl)).trans hz)))
    exact ⟨sumSnd y, hy, ((Hom.sumSnd_sumFun _ _ y).symm.trans (congrArg sumSnd hyz)).trans
      (sumSnd_sumMk ⟨z.proj, 0⟩ z rfl)⟩
  · obtain ⟨y₁, hy₁, hyz₁⟩ := h.1 i (sumFst z) hx (congrArg sumFst hz)
    obtain ⟨y₂, hy₂, hyz₂⟩ := h.2 i (sumSnd z) hx
      ((Hom.sumSnd_sumFun _ _ z).symm.trans (congrArg sumSnd hz))
    refine ⟨sumMk y₁ y₂ (hy₁.trans hy₂.symm), hy₁, ?_⟩
    exact sum_ext (z := Hom.sumFun (E.d i) (F.d i) (sumMk y₁ y₂ (hy₁.trans hy₂.symm))) hyz₁
      ((Hom.sumSnd_sumFun _ _ _).trans ((congrArg (F.d i).toFun (sumSnd_sumMk y₁ y₂ _)).trans hyz₂))

/-- The support of a direct sum of complexes is the union of the supports. -/
theorem support_sum (E F : GComplex.{u, v, w} G X) :
    (E.sum F).support = E.support ∪ F.support := by
  ext x
  show ¬ (E.sum F).IsExactAt x ↔ ¬ E.IsExactAt x ∨ ¬ F.IsExactAt x
  rw [isExactAt_sum_iff, not_and_or]

end GComplex

end Topology
