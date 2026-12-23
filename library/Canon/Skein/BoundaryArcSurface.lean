/-
Marked surfaces with boundary arcs, their embeddings and the composite of two embeddings.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval

/-!
# Marked surfaces with boundary arcs and their embeddings

A marked surface, in the sense of Korinman's survey of stated skein algebras, is a compact
oriented surface with a finite set of boundary arcs: orientation-preserving immersions of the
closed unit interval into the boundary that are embeddings on the open interval and have
pairwise disjoint interiors.  An embedding of marked surfaces is a proper orientation-preserving
embedding of the surfaces that sends every boundary arc into a boundary arc, together with a
total order on the arcs sent into each boundary arc.  Two embeddings are composed with the
lexicographic order.  The category that marked surfaces and their embeddings form is in
`Canon.Skein.BoundaryArcCategory`.

## Main definitions

* `Skein.IsBoundaryArc o a`: the map `a` of the closed unit interval is a boundary arc of the
  surface with the orientation `o`.
* `Skein.BoundaryArcSurface`: a marked surface.
* `Skein.SendsInto f a a'`: the map `f` sends the arc `a` into the arc `a'`, that is,
  `f ∘ a = a' ∘ φ` for an increasing diffeomorphism `φ` onto a closed subinterval.
* `Skein.BoundaryArcSurface.Embedding M N`: an embedding of marked surfaces.
* `Skein.BoundaryArcSurface.Embedding.comp`: the composite of two embeddings, with the
  lexicographic order.

## Main statements

* `Skein.BoundaryArcSurface.eq_of_sendsInto`: a map sends an arc into at most one boundary arc.
* `Skein.BoundaryArcSurface.Embedding.comp_le_iff`: the order of a composite on two arcs, in
  terms of the boundary arcs into which the first embedding sends them.
-/

open scoped Manifold ContDiff Topology

open Set

universe u

namespace Skein

section Arc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The map `a` from the closed unit interval to the oriented surface `S` is a **boundary arc**:
an orientation-preserving immersion into the boundary of `S` whose restriction to the open
interval is an embedding.  Near every parameter `t₀` it has the form `a t = ψ (0, -g t)` for an
orientation-preserving chart `ψ` of `S` at the boundary, defined on the half-plane `{x₀ ≥ 0}`,
and a smooth function `g` on the real line with positive derivative; the boundary line of the
half-plane is oriented in the direction of decreasing `x₁`, which `ψ` carries to the direction
of the boundary of `S`.  The two end points of the arc may coincide. -/
def IsBoundaryArc (o : Manifold.Orientation (𝓡∂ 2) S) (a : unitInterval → S) : Prop :=
  (∀ t₀ : unitInterval, ∃ (ψ : EuclideanHalfSpace 2 → S) (g : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧
    ContDiff ℝ ∞ g ∧ (∀ s, 0 < deriv g s) ∧
      ∀ᶠ t in 𝓝 t₀, a t = ψ ⟨!₂[0, -g t], by simp⟩) ∧
    Topology.IsEmbedding ((Ioo (0 : unitInterval) 1).domRestrict a)

end Arc

/-- A **marked surface** `(Σ, A)`: a compact oriented surface `Σ`, here a compact Hausdorff
smooth manifold modelled on the closed half-plane, whose boundary may be empty, together with a
finite set `A` of boundary arcs.  A boundary arc is an orientation-preserving immersion of the
closed unit interval into the boundary of `Σ` whose restriction to the open interval is an
embedding (`Skein.IsBoundaryArc`), and the interiors of two different arcs of `A`, that is,
the images of the open interval, are disjoint.  Two arcs may have a common end point, the
surface need not be connected, and `A` may be empty.

See more: korinman-stated-skein-survey p.3
Convention: the boundary is oriented with the outward normal first, as for `Skein.BoundaryEdgeSurface`; an arc is a map of the closed unit interval, and `A` is a set of such maps, so an arc is not identified with its image. -/
structure BoundaryArcSurface : Type (u + 1) where
  /-- The surface. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  /-- The set `A` of boundary arcs. -/
  arcs : Set (unitInterval → carrier)
  /-- There are finitely many boundary arcs. -/
  finite_arcs : arcs.Finite
  /-- Every member of `A` is a boundary arc. -/
  isBoundaryArc : ∀ a ∈ arcs, IsBoundaryArc orientation a
  /-- The interiors of two different boundary arcs are disjoint. -/
  disjoint : ∀ a ∈ arcs, ∀ b ∈ arcs, a ≠ b →
    Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1)

namespace BoundaryArcSurface

instance : CoeSort BoundaryArcSurface.{u} (Type u) := ⟨carrier⟩

variable (M : BoundaryArcSurface.{u})

instance : TopologicalSpace M := M.topologicalSpace

instance : T2Space M := M.t2Space

instance : CompactSpace M := M.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) M := M.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ M := M.isManifold

end BoundaryArcSurface

/-- The map `f` **sends the arc `a` into the arc `a'`**: `f ∘ a = a' ∘ φ` for an increasing
diffeomorphism `φ` of the closed unit interval onto a closed subinterval of it.  Such a `φ` is
the restriction of a smooth function on the real line with positive derivative that maps the
unit interval into itself. -/
def SendsInto {S S' : Type*} (f : S → S') (a : unitInterval → S) (a' : unitInterval → S') :
    Prop :=
  ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
    ∀ t : unitInterval, ∃ t' : unitInterval, (t' : ℝ) = φ t ∧ f (a t) = a' t'

section SendsInto

variable {S S' S'' : Type*} {f : S → S'} {g : S' → S''} {a : unitInterval → S}
  {a' : unitInterval → S'} {a'' : unitInterval → S''}

/-- The identity map sends every arc into itself. -/
protected theorem SendsInto.id (a : unitInterval → S) : SendsInto id a a :=
  ⟨id, contDiff_id, fun s => by rw [deriv_id]; exact one_pos, fun t => ⟨t, rfl, rfl⟩⟩

/-- If `f` sends `a` into `a'` and `g` sends `a'` into `a''`, then `g ∘ f` sends `a` into
`a''`. -/
protected theorem SendsInto.comp (hg : SendsInto g a' a'') (hf : SendsInto f a a') :
    SendsInto (g ∘ f) a a'' := by
  obtain ⟨φ, hφ, hφ', h⟩ := hf
  obtain ⟨χ, hχ, hχ', h'⟩ := hg
  refine ⟨χ ∘ φ, hχ.comp hφ, fun s => ?_, fun t => ?_⟩
  · rw [deriv_comp s (hχ.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    exact mul_pos (hχ' _) (hφ' s)
  · obtain ⟨t', ht', e⟩ := h t
    obtain ⟨t'', ht'', e'⟩ := h' t'
    exact ⟨t'', by rw [ht'', ht', Function.comp_apply], by rw [Function.comp_apply, e, e']⟩

/-- If `f` sends `a` into `a'`, then the image under `f` of the middle point of `a` is an
interior point of `a'`. -/
theorem SendsInto.exists_mem_Ioo (h : SendsInto f a a') :
    ∃ t' ∈ Ioo (0 : unitInterval) 1, f (a ⟨1 / 2, by norm_num, by norm_num⟩) = a' t' := by
  obtain ⟨φ, -, hφ', h⟩ := h
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  obtain ⟨t₀, h₀, -⟩ := h 0
  obtain ⟨t₁, h₁, -⟩ := h 1
  obtain ⟨t', ht', e⟩ := h ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨t', ⟨?_, ?_⟩, e⟩
  · have h2 : φ ((0 : unitInterval) : ℝ) < φ (1 / 2) := hmono (by norm_num)
    rw [← Subtype.coe_lt_coe, ht']
    exact lt_of_le_of_lt (by rw [← h₀]; exact t₀.2.1) h2
  · have h2 : φ (1 / 2) < φ ((1 : unitInterval) : ℝ) := hmono (by norm_num)
    rw [← Subtype.coe_lt_coe, ht']
    exact lt_of_lt_of_le h2 (by rw [← h₁]; exact t₁.2.2)

end SendsInto

namespace BoundaryArcSurface

/-- A map sends an arc into at most one boundary arc of a marked surface: two boundary arcs
into which it is sent have a common interior point. -/
theorem eq_of_sendsInto (N : BoundaryArcSurface.{u}) {S : Type*} {f : S → N}
    {a : unitInterval → S} {b b' : unitInterval → N} (hb : b ∈ N.arcs) (hb' : b' ∈ N.arcs)
    (h : SendsInto f a b) (h' : SendsInto f a b') : b = b' := by
  by_contra hne
  obtain ⟨t, ht, e⟩ := h.exists_mem_Ioo
  obtain ⟨t', ht', e'⟩ := h'.exists_mem_Ioo
  exact Set.disjoint_left.1 (N.disjoint b hb b' hb' hne) ⟨t, ht, e.symm⟩ ⟨t', ht', e'.symm⟩

/-- An **embedding of marked surfaces** `(Σ, A) → (Σ', A')`: a proper embedding `f : Σ → Σ'`
of the surfaces that is smooth and preserves orientation and sends every boundary arc `a ∈ A`
into some boundary arc `a' ∈ A'`, that is, `f ∘ a = a' ∘ φ` for an increasing diffeomorphism
`φ` of the unit interval onto a closed subinterval (`Skein.SendsInto`), together with, for each
boundary arc `b ∈ A'`, a total order on the set of the arcs of `A` that `f` sends into `b`.
The orders are one relation `le` on `A`, which relates only arcs sent into the same boundary
arc.

See more: korinman-stated-skein-survey p.3
Convention: a proper embedding is a topological embedding that is a proper map; the total orders for all `b` are one relation `le`, so where a single arc is sent into `b` there is no choice; an arc is sent into at most one boundary arc, as interiors of different arcs are disjoint. -/
@[ext]
structure Embedding (M N : BoundaryArcSurface.{u}) where
  /-- The map of surfaces. -/
  toFun : M → N
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ toFun
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding toFun
  /-- The map is proper. -/
  isProperMap : IsProperMap toFun
  /-- The map preserves orientation. -/
  preserves : M.orientation.Preserves N.orientation toFun
  /-- Every boundary arc is sent into a boundary arc. -/
  exists_sendsInto : ∀ a ∈ M.arcs, ∃ a' ∈ N.arcs, SendsInto toFun a a'
  /-- The order on the arcs sent into the same boundary arc. -/
  le : (unitInterval → M) → (unitInterval → M) → Prop
  /-- The order relates only boundary arcs that are sent into the same boundary arc. -/
  exists_of_le : ∀ a₁ a₂, le a₁ a₂ → a₁ ∈ M.arcs ∧ a₂ ∈ M.arcs ∧
    ∃ b ∈ N.arcs, SendsInto toFun a₁ b ∧ SendsInto toFun a₂ b
  /-- The order is reflexive. -/
  le_refl : ∀ a ∈ M.arcs, le a a
  /-- The order is transitive. -/
  le_trans : ∀ a₁ a₂ a₃, le a₁ a₂ → le a₂ a₃ → le a₁ a₃
  /-- The order is antisymmetric. -/
  le_antisymm : ∀ a₁ a₂, le a₁ a₂ → le a₂ a₁ → a₁ = a₂
  /-- Two arcs sent into the same boundary arc are comparable. -/
  le_total : ∀ a₁ ∈ M.arcs, ∀ a₂ ∈ M.arcs, ∀ b ∈ N.arcs,
    SendsInto toFun a₁ b → SendsInto toFun a₂ b → le a₁ a₂ ∨ le a₂ a₁

namespace Embedding

variable {M N P : BoundaryArcSurface.{u}}

/-- The **composite** of two embeddings of marked surfaces `f : (Σ, A) → (Σ', A')` and
`g : (Σ', A') → (Σ'', A'')`: the composite map `g ∘ f`, with the lexicographic order.  Of two
arcs `a₁`, `a₂` of `A`, sent by `f` into the boundary arcs `b₁`, `b₂` of `A'`, the arc `a₁` is
below `a₂` when `b₁` is strictly below `b₂` in the order of `g`, or when `b₁ = b₂` and `a₁` is
below `a₂` in the order of `f`.

See more: korinman-stated-skein-survey p.3; entries p.8234
Convention: `f.comp g` applies `f` first; `le` is the non-strict order, so `a₁ < a₂` of the passage reads `le a₁ a₂` with `a₁ ≠ a₂`; the survey forms the category of marked surfaces and names no order for a composite: the lexicographic one is taken. -/
protected def comp (f : Embedding M N) (g : Embedding N P) : Embedding M P where
  toFun := g.toFun ∘ f.toFun
  contMDiff := g.contMDiff.comp f.contMDiff
  isEmbedding := g.isEmbedding.comp f.isEmbedding
  isProperMap := g.isProperMap.comp f.isProperMap
  preserves := g.preserves.comp f.preserves (g.contMDiff.mdifferentiable (by simp))
    (f.contMDiff.mdifferentiable (by simp))
  exists_sendsInto a ha := by
    obtain ⟨b, hb, hab⟩ := f.exists_sendsInto a ha
    obtain ⟨c, hc, hbc⟩ := g.exists_sendsInto b hb
    exact ⟨c, hc, hbc.comp hab⟩
  le a₁ a₂ := a₁ ∈ M.arcs ∧ a₂ ∈ M.arcs ∧ ∃ b₁ ∈ N.arcs, ∃ b₂ ∈ N.arcs,
    SendsInto f.toFun a₁ b₁ ∧ SendsInto f.toFun a₂ b₂ ∧
      ((g.le b₁ b₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ f.le a₁ a₂))
  exists_of_le := by
    rintro a₁ a₂ ⟨ha₁, ha₂, b₁, hb₁, b₂, hb₂, h₁, h₂, h⟩
    refine ⟨ha₁, ha₂, ?_⟩
    rcases h with ⟨hle, -⟩ | ⟨rfl, -⟩
    · obtain ⟨-, -, c, hc, hc₁, hc₂⟩ := g.exists_of_le b₁ b₂ hle
      exact ⟨c, hc, hc₁.comp h₁, hc₂.comp h₂⟩
    · obtain ⟨c, hc, hbc⟩ := g.exists_sendsInto b₁ hb₁
      exact ⟨c, hc, hbc.comp h₁, hbc.comp h₂⟩
  le_refl a ha := by
    obtain ⟨b, hb, hab⟩ := f.exists_sendsInto a ha
    exact ⟨ha, ha, b, hb, b, hb, hab, hab, Or.inr ⟨rfl, f.le_refl a ha⟩⟩
  le_trans := by
    rintro a₁ a₂ a₃ ⟨ha₁, -, b₁, hb₁, b₂, hb₂, h₁, h₂, h⟩ ⟨-, ha₃, b₂', hb₂', b₃, hb₃, h₂', h₃, h'⟩
    obtain rfl := N.eq_of_sendsInto hb₂ hb₂' h₂ h₂'
    refine ⟨ha₁, ha₃, b₁, hb₁, b₃, hb₃, h₁, h₃, ?_⟩
    rcases h with ⟨hle, hne⟩ | ⟨rfl, hle⟩ <;> rcases h' with ⟨hle', hne'⟩ | ⟨rfl, hle'⟩
    · refine Or.inl ⟨g.le_trans _ _ _ hle hle', ?_⟩
      rintro rfl
      exact hne (g.le_antisymm _ _ hle hle')
    · exact Or.inl ⟨hle, hne⟩
    · exact Or.inl ⟨hle', hne'⟩
    · exact Or.inr ⟨rfl, f.le_trans _ _ _ hle hle'⟩
  le_antisymm := by
    rintro a₁ a₂ ⟨-, -, b₁, hb₁, b₂, hb₂, h₁, h₂, h⟩ ⟨-, -, b₂', hb₂', b₁', hb₁', h₂', h₁', h'⟩
    obtain rfl := N.eq_of_sendsInto hb₂ hb₂' h₂ h₂'
    obtain rfl := N.eq_of_sendsInto hb₁ hb₁' h₁ h₁'
    rcases h with ⟨hle, hne⟩ | ⟨rfl, hle⟩ <;> rcases h' with ⟨hle', hne'⟩ | ⟨heq, hle'⟩
    · exact absurd (g.le_antisymm _ _ hle hle') hne
    · exact absurd heq.symm hne
    · exact absurd rfl hne'
    · exact f.le_antisymm _ _ hle hle'
  le_total := by
    intro a₁ ha₁ a₂ ha₂ c hc h₁ h₂
    obtain ⟨b₁, hb₁, hab₁⟩ := f.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, hab₂⟩ := f.exists_sendsInto a₂ ha₂
    obtain ⟨c₁, hc₁, hbc₁⟩ := g.exists_sendsInto b₁ hb₁
    obtain ⟨c₂, hc₂, hbc₂⟩ := g.exists_sendsInto b₂ hb₂
    rw [P.eq_of_sendsInto hc₁ hc (hbc₁.comp hab₁) h₁] at hbc₁
    rw [P.eq_of_sendsInto hc₂ hc (hbc₂.comp hab₂) h₂] at hbc₂
    by_cases hb : b₁ = b₂
    · subst hb
      rcases f.le_total a₁ ha₁ a₂ ha₂ b₁ hb₁ hab₁ hab₂ with h | h
      · exact Or.inl ⟨ha₁, ha₂, b₁, hb₁, b₁, hb₁, hab₁, hab₂, Or.inr ⟨rfl, h⟩⟩
      · exact Or.inr ⟨ha₂, ha₁, b₁, hb₁, b₁, hb₁, hab₂, hab₁, Or.inr ⟨rfl, h⟩⟩
    · rcases g.le_total b₁ hb₁ b₂ hb₂ c hc hbc₁ hbc₂ with h | h
      · exact Or.inl ⟨ha₁, ha₂, b₁, hb₁, b₂, hb₂, hab₁, hab₂, Or.inl ⟨h, hb⟩⟩
      · exact Or.inr ⟨ha₂, ha₁, b₂, hb₂, b₁, hb₁, hab₂, hab₁, Or.inl ⟨h, Ne.symm hb⟩⟩

/-- The order of a composite on two boundary arcs `a₁`, `a₂` that `f` sends into the boundary
arcs `b₁`, `b₂`: the arc `a₁` is below `a₂` exactly when `b₁` is strictly below `b₂` in the
order of `g`, or `b₁ = b₂` and `a₁` is below `a₂` in the order of `f`. -/
theorem comp_le_iff (f : Embedding M N) (g : Embedding N P) {a₁ a₂ : unitInterval → M}
    {b₁ b₂ : unitInterval → N} (ha₁ : a₁ ∈ M.arcs) (ha₂ : a₂ ∈ M.arcs) (hb₁ : b₁ ∈ N.arcs)
    (hb₂ : b₂ ∈ N.arcs) (h₁ : SendsInto f.toFun a₁ b₁) (h₂ : SendsInto f.toFun a₂ b₂) :
    (f.comp g).le a₁ a₂ ↔ (g.le b₁ b₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ f.le a₁ a₂) := by
  constructor
  · rintro ⟨-, -, b₁', hb₁', b₂', hb₂', h₁', h₂', h⟩
    rw [N.eq_of_sendsInto hb₁ hb₁' h₁ h₁', N.eq_of_sendsInto hb₂ hb₂' h₂ h₂']
    exact h
  · exact fun h => ⟨ha₁, ha₂, b₁, hb₁, b₂, hb₂, h₁, h₂, h⟩

end Embedding

end BoundaryArcSurface

end Skein
