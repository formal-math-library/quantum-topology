import Canon.Topology.BorelConstruction
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Topology.FiberBundle.BorelConstruction
import Canon.Topology.HomotopyFixedPoint
import Canon.Lemmas.MilnorJoin.Vertex
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Tests for the Borel construction and for homotopy fixed points as sections

The classes of `EG ×_G X` are the orbits of the diagonal action; the projection to `BG` is a
continuous open surjection whose fibre over the base point is a copy of `X`. The sections of the
projection are the maps `[e] ↦ [e, f e]` for the continuous equivariant maps `f : EG → X`, each
given by exactly one `f`: the homotopy fixed points are the points of the homotopy fixed point
space; for the trivial action they are the continuous maps `BG → X`. A fixed point of `X` gives
a homotopy fixed point; the value `x` of a homotopy fixed point at the base point has all its
translates `g • x` in its own path component, so a free action on a discrete space has no
homotopy fixed point. Homotopy fixed points are weaker than fixed points: `EG` itself is
contractible with a free action, and the identity map makes it a space with a homotopy fixed
point and no fixed point. The Borel construction is the associated bundle of Milnor's universal
bundle.
-/

namespace MulAction

open MilnorJoin Function Set Topology

universe u v

namespace BorelConstruction

section Classes

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

/-- Two pairs have the same class in `EG ×_G X` exactly when one is a translate of the other
under the diagonal action. -/
theorem mk_eq_mk_iff {e e' : Point G} {x x' : X} :
    (mk e x : borelSpace G X) = mk e' x' ↔ ∃ g : G, g • e = e' ∧ g • x = x' := by
  constructor
  · intro h
    have key : ∀ p q : Point G × X, Relation.EqvGen (Rel G X) p q →
        ∃ g : G, g • p.1 = q.1 ∧ g • p.2 = q.2 := by
      intro p q hpq
      induction hpq with
      | rel p q h =>
        obtain ⟨g, rfl⟩ := h
        exact ⟨g, rfl, rfl⟩
      | refl p => exact ⟨1, one_smul _ _, one_smul _ _⟩
      | symm p q _ ih =>
        obtain ⟨g, h1, h2⟩ := ih
        exact ⟨g⁻¹, by rw [← h1, inv_smul_smul], by rw [← h2, inv_smul_smul]⟩
      | trans p q r _ _ ih1 ih2 =>
        obtain ⟨g, h1, h2⟩ := ih1
        obtain ⟨k, k1, k2⟩ := ih2
        exact ⟨k * g, by rw [mul_smul, h1, k1], by rw [mul_smul, h2, k2]⟩
    exact key (e, x) (e', x') (Quot.eqvGen_exact h)
  · rintro ⟨g, rfl, rfl⟩
    exact Quot.sound ⟨g, rfl⟩

/-- The diagonal translates of a pair have the same class: `[g • e, g • x] = [e, x]`. -/
theorem mk_smul (g : G) (e : Point G) (x : X) :
    (mk (g • e) (g • x) : borelSpace G X) = mk e x :=
  (mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩).symm

/-- Every point of `EG ×_G X` is the class of a pair. -/
theorem exists_rep (y : borelSpace G X) : ∃ e x, y = mk e x := by
  induction y using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- The projection sends the class of `(e, x)` to the class of `e` in `BG`. -/
theorem proj_mk (e : Point G) (x : X) :
    proj (mk e x : borelSpace G X) = MilnorJoin.proj G e :=
  rfl

/-- Over a point `e` of `EG`, the classes `[e, x]` are different for different `x`: the action
of `G` on `EG` is free. -/
theorem mk_right_injective (e : Point G) :
    Injective (mk e : X → borelSpace G X) := fun x x' h => by
  obtain ⟨g, hg, hx⟩ := mk_eq_mk_iff.1 h
  rw [← hx, eq_one_of_smul_eq hg, one_smul]

/-- A point of `EG ×_G X` over the class of `e` is the class `[e, x]` of exactly one `x`. -/
theorem existsUnique_mk_eq {y : borelSpace G X} {e : Point G}
    (h : proj y = MilnorJoin.proj G e) : ∃! x : X, mk e x = y := by
  obtain ⟨e', x', rfl⟩ := exists_rep y
  obtain ⟨g, hg⟩ := proj_eq_proj_iff.1 h
  obtain rfl : g • e = e' := hg
  have key : (mk e (g⁻¹ • x') : borelSpace G X) = mk (g • e) x' := by
    rw [← mk_smul g e (g⁻¹ • x'), smul_inv_smul]
  exact ⟨g⁻¹ • x', key, fun x hx => mk_right_injective e (hx.trans key.symm)⟩

/-- The fibre of the projection over the base point of `BG`, the class of the vertex `1`, is the
set of the classes `[1, x]`, a copy of `X`. -/
theorem proj_preimage_basePoint :
    (proj : borelSpace G X → MilnorJoin.Base G) ⁻¹' {MilnorJoin.proj G (vertex 1)} =
      range (mk (vertex 1)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, -⟩ := existsUnique_mk_eq (y := y) (e := vertex 1) hy
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- The projection of the Borel construction to `BG` is surjective when `X` is not empty. -/
theorem surjective_proj [Nonempty X] : Surjective (proj : borelSpace G X → MilnorJoin.Base G) :=
  fun b => by
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact ⟨mk e (Classical.arbitrary X), rfl⟩

end Classes

section Topology

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The Borel construction has the quotient topology of `EG × X`, and the quotient map is
open. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun p : Point G × X => (mk p.1 p.2 : borelSpace G X) := by
  refine ⟨fun y => ?_, continuous_quot_mk, fun U hU => ?_⟩
  · obtain ⟨e, x, rfl⟩ := exists_rep y
    exact ⟨(e, x), rfl⟩
  · have h : (Quot.mk (Rel G X)) ⁻¹'
        ((fun p : Point G × X => (mk p.1 p.2 : borelSpace G X)) '' U) =
          ⋃ g : G, (fun p : Point G × X => g • p) '' U := by
      ext p
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨q, hq, hqp⟩
        obtain ⟨g, h1, h2⟩ := mk_eq_mk_iff.1 hqp
        exact ⟨g, q, hq, Prod.ext h1 h2⟩
      · rintro ⟨g, q, hq, rfl⟩
        exact ⟨q, hq, (mk_smul g q.1 q.2).symm⟩
    change IsOpen ((Quot.mk (Rel G X)) ⁻¹'
      ((fun p : Point G × X => (mk p.1 p.2 : borelSpace G X)) '' U))
    rw [h]
    exact isOpen_iUnion fun g => isOpenMap_smul g U hU

/-- The projection of the Borel construction to `BG` is continuous. -/
theorem continuous_proj : Continuous (proj : borelSpace G X → Base G) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (MilnorJoin.continuous_proj.comp continuous_fst)

/-- The inclusion `x ↦ [1, x]` of `X` as the fibre over the base point is continuous. -/
theorem continuous_mk_vertex :
    Continuous (mk (vertex 1) : X → borelSpace G X) :=
  isOpenQuotientMap_mk.continuous.comp (continuous_const.prodMk continuous_id)

end Topology

end BorelConstruction

namespace HomotopyFixedPoint

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A homotopy fixed point is determined by its values. -/
theorem ext_of_apply {s t : HomotopyFixedPoint G X}
    (h : ∀ e, s.toFun (MilnorJoin.proj G e) = t.toFun (MilnorJoin.proj G e)) : s = t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  congr
  ext b
  obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
  exact h e

/-- A continuous equivariant map `f : EG → X` gives exactly one homotopy fixed point, the section
`[e] ↦ [e, f e]`. -/
theorem existsUnique_of_equivariant (f : C(Point G, X))
    (hf : ∀ (g : G) (e : Point G), f (g • e) = g • f e) :
    ∃! s : HomotopyFixedPoint G X,
      ∀ e, s.toFun (MilnorJoin.proj G e) = BorelConstruction.mk e (f e) := by
  have hq : IsQuotientMap (MilnorJoin.proj G) := isQuotientMap_quotient_mk'
  refine ⟨⟨⟨Quotient.lift (fun e => BorelConstruction.mk e (f e)) fun e e' h => ?_, ?_⟩,
    ?_⟩, fun _ => rfl, fun t ht => ext_of_apply fun e => (ht e).trans rfl⟩
  · obtain ⟨g, rfl⟩ := h
    change BorelConstruction.mk (g • e') (f (g • e')) = BorelConstruction.mk e' (f e')
    rw [hf, BorelConstruction.mk_smul]
  · exact hq.continuous_iff.2 (BorelConstruction.isOpenQuotientMap_mk.continuous.comp
      (continuous_id.prodMk f.continuous))
  · intro b
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    rfl

/-- Every homotopy fixed point is the section `[e] ↦ [e, f e]` of exactly one continuous
equivariant map `f : EG → X`: over the open set `tᵢ ≠ 0` of `EG`, where the coordinate `gᵢ`
is continuous, `f e = gᵢ(e) • φ (s [e])` for the continuous map `φ [e, x] = gᵢ(e)⁻¹ • x`
on the part of the Borel construction over it. -/
theorem existsUnique_equivariant (s : HomotopyFixedPoint G X) :
    ∃! f : C(Point G, X), (∀ (g : G) (e : Point G), f (g • e) = g • f e) ∧
      ∀ e, s.toFun (MilnorJoin.proj G e) = BorelConstruction.mk e (f e) := by
  classical
  have hex : ∀ e : Point G,
      ∃! x : X, BorelConstruction.mk e x = s.toFun (MilnorJoin.proj G e) :=
    fun e => BorelConstruction.existsUnique_mk_eq (s.proj_toFun _)
  choose f hf hfu using hex
  beta_reduce at hf hfu
  have hequiv : ∀ (g : G) (e : Point G), f (g • e) = g • f e := fun g e => by
    refine (hfu (g • e) (g • f e) ?_).symm
    rw [BorelConstruction.mk_smul, hf e]
    exact congrArg s.toFun
      (Quotient.sound ⟨g, rfl⟩ : MilnorJoin.proj G (g • e) = MilnorJoin.proj G e).symm
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun e₀ => ?_
    obtain ⟨i, hi⟩ := exists_weight_ne_zero e₀
    have hUo : IsOpen {e : Point G | e.weight i ≠ 0} := isOpen_weight_ne_zero i
    let ψ : Point G × X → X := fun p =>
      if p.1.weight i ≠ 0 then (p.1.coord i)⁻¹ • p.2 else f e₀
    have hψ : ∀ (e : Point G) (x : X) (g : G), ψ (g • e, g • x) = ψ (e, x) :=
        fun e x g => by
      by_cases h : e.weight i ≠ 0
      · have h' : (g • e).weight i ≠ 0 := h
        simp only [ψ, if_pos h, if_pos h', smul_coord_of_ne h]
        rw [mul_inv_rev, mul_smul, inv_smul_smul]
      · have h' : ¬ (g • e).weight i ≠ 0 := h
        simp only [ψ, if_neg h, if_neg h']
    let φ : borelSpace G X → X := Quot.lift ψ fun p q h => by
      obtain ⟨g, rfl⟩ := h
      exact (hψ p.1 p.2 g).symm
    have hψc : ContinuousOn ψ ({e : Point G | e.weight i ≠ 0} ×ˢ univ) := by
      have h : ContinuousOn (fun p : Point G × X => (p.1.coord i)⁻¹ • p.2)
          ({e : Point G | e.weight i ≠ 0} ×ˢ univ) :=
        (((continuousOn_coord i).comp continuousOn_fst fun p hp => hp.1).inv).smul
          continuousOn_snd
      exact h.congr fun p hp => if_pos hp.1
    have hφc : ∀ e : Point G, e.weight i ≠ 0 → ∀ x,
        ContinuousAt φ (BorelConstruction.mk e x) := fun e he x =>
      ((BorelConstruction.isOpenQuotientMap_mk (G := G) (X := X)).continuousAt_comp_iff
        (g := φ) (x := (e, x))).1
        (hψc.continuousAt ((hUo.prod isOpen_univ).mem_nhds ⟨he, mem_univ _⟩))
    have hloc : ∀ e : Point G, e.weight i ≠ 0 →
        f e = e.coord i • φ (s.toFun (MilnorJoin.proj G e)) := fun e he => by
      rw [← hf e]
      change f e = e.coord i • ψ (e, f e)
      simp only [ψ, if_pos he]
      rw [smul_inv_smul]
    have h1 : ContinuousAt (fun e : Point G => e.coord i) e₀ :=
      (continuousOn_coord i).continuousAt (hUo.mem_nhds hi)
    have h3 : ContinuousAt φ (s.toFun (MilnorJoin.proj G e₀)) := by
      rw [← hf e₀]
      exact hφc e₀ hi _
    have h2 : ContinuousAt (fun e : Point G => φ (s.toFun (MilnorJoin.proj G e))) e₀ :=
      ContinuousAt.comp (f := fun e => s.toFun (MilnorJoin.proj G e)) h3
        (s.toFun.continuous.comp MilnorJoin.continuous_proj).continuousAt
    exact (h1.smul h2).congr (Filter.eventuallyEq_of_mem (hUo.mem_nhds hi) hloc).symm
  refine ⟨⟨f, hcont⟩, ⟨hequiv, fun e => (hf e).symm⟩, fun f' hf' => ?_⟩
  ext e
  exact hfu e (f' e) (hf'.2 e).symm

/-- The homotopy fixed points are the points of the homotopy fixed point space `X^{hG}`, the
space of the equivariant maps `EG → X`: sending `f` to the section `[e] ↦ [e, f e]` is a
bijection. -/
theorem exists_bijective_homotopyFixedPoints :
    ∃ Φ : homotopyFixedPoints G X → HomotopyFixedPoint G X, Bijective Φ ∧
      ∀ (f : homotopyFixedPoints G X) (e : Point G),
        (Φ f).toFun (MilnorJoin.proj G e) = BorelConstruction.mk e (f.1 e) := by
  choose Φ hΦ hΦu using fun f : homotopyFixedPoints G X => existsUnique_of_equivariant f.1 f.2
  refine ⟨Φ, ⟨fun f f' h => Subtype.ext (ContinuousMap.ext fun e => ?_), fun s => ?_⟩, hΦ⟩
  · exact BorelConstruction.mk_right_injective e ((hΦ f e).symm.trans (h ▸ hΦ f' e))
  · obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := existsUnique_equivariant s
    exact ⟨⟨f, hf1⟩, (hΦu ⟨f, hf1⟩ s hf2).symm⟩

/-- A fixed point `x` of the action gives a homotopy fixed point, the section `[e] ↦ [e, x]`. -/
theorem exists_of_fixed {x : X} (hx : ∀ g : G, g • x = x) :
    ∃ s : HomotopyFixedPoint G X,
      ∀ e, s.toFun (MilnorJoin.proj G e) = BorelConstruction.mk e x := by
  obtain ⟨s, hs, -⟩ := existsUnique_of_equivariant (G := G) (ContinuousMap.const (Point G) x)
    fun g _ => (hx g).symm
  exact ⟨s, hs⟩

/-- For the trivial action the homotopy fixed points are the continuous maps `BG → X`, as for
the product `BG × X`: every continuous `φ : BG → X` gives exactly one homotopy fixed point, the
section `[e] ↦ [e, φ [e]]`. -/
theorem existsUnique_of_trivial (h : ∀ (g : G) (x : X), g • x = x)
    (φ : C(MilnorJoin.Base G, X)) :
    ∃! s : HomotopyFixedPoint G X, ∀ e, s.toFun (MilnorJoin.proj G e) =
      BorelConstruction.mk e (φ (MilnorJoin.proj G e)) :=
  existsUnique_of_equivariant (φ.comp ⟨MilnorJoin.proj G, continuous_quotient_mk'⟩) fun g e => by
    rw [h]
    exact congrArg φ (Quotient.sound ⟨g, rfl⟩)

/-- For the trivial action every homotopy fixed point is the section `[e] ↦ [e, φ [e]]` of
exactly one continuous map `φ : BG → X`. -/
theorem existsUnique_map_of_trivial (h : ∀ (g : G) (x : X), g • x = x)
    (s : HomotopyFixedPoint G X) :
    ∃! φ : C(MilnorJoin.Base G, X), ∀ e, s.toFun (MilnorJoin.proj G e) =
      BorelConstruction.mk e (φ (MilnorJoin.proj G e)) := by
  have hq : IsQuotientMap (MilnorJoin.proj G) := isQuotientMap_quotient_mk'
  obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := existsUnique_equivariant s
  refine ⟨⟨Quotient.lift f fun e e' hh => ?_, hq.continuous_iff.2 f.continuous⟩, hf2,
    fun ψ hψ => ?_⟩
  · obtain ⟨g, rfl⟩ := hh
    rw [hf1, h]
  · ext b
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact BorelConstruction.mk_right_injective e ((hψ e).symm.trans (hf2 e))

/-- The value of a homotopy fixed point at the base point of `BG`, the class of the vertex `1`,
is the class `[1, x]` of exactly one point `x` of `X`. -/
theorem existsUnique_value (s : HomotopyFixedPoint G X) :
    ∃! x : X, s.toFun (MilnorJoin.proj G (vertex 1)) = BorelConstruction.mk (vertex 1) x := by
  obtain ⟨x, hx, hxu⟩ := BorelConstruction.existsUnique_mk_eq (s.proj_toFun
    (MilnorJoin.proj G (vertex 1)))
  exact ⟨x, hx.symm, fun y hy => hxu y hy.symm⟩

/-- Being the value of a homotopy fixed point is a condition on `x`: every translate `g • x` of
the value `x` at the base point lies in the path component of `x`. -/
theorem joined_smul_of_value (s : HomotopyFixedPoint G X) {x : X}
    (hx : s.toFun (MilnorJoin.proj G (vertex 1)) = BorelConstruction.mk (vertex 1) x) (g : G) :
    Joined (g • x) x := by
  obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := existsUnique_equivariant s
  have h1 : f (vertex 1) = x :=
    BorelConstruction.mk_right_injective (vertex 1) ((hf2 (vertex 1)).symm.trans hx)
  have h2 : f (g • vertex 1) = g • x := by rw [hf1, h1]
  rw [← h2, ← h1]
  exact ⟨(PathConnectedSpace.somePath (g • vertex (1 : G)) (vertex 1)).map f.continuous⟩

end HomotopyFixedPoint

section Examples

/-- Example: for the action of `{1, -1}` on the real line by the sign, the fixed point `0` gives
a homotopy fixed point with value `0` at the base point. -/
theorem HomotopyFixedPoint.exists_units_int_real :
    ∃ s : HomotopyFixedPoint ℤˣ ℝ,
      s.toFun (MilnorJoin.proj ℤˣ (vertex 1)) = BorelConstruction.mk (vertex 1) 0 := by
  obtain ⟨s, hs⟩ := HomotopyFixedPoint.exists_of_fixed (G := ℤˣ) (x := (0 : ℝ))
    fun g => smul_zero g
  exact ⟨s, hs _⟩

/-- The action of `{1, -1}` on itself by translation has no homotopy fixed point: it moves
every point to another path component. -/
theorem HomotopyFixedPoint.isEmpty_units_int : IsEmpty (HomotopyFixedPoint ℤˣ ℤˣ) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x, hx, -⟩ := s.existsUnique_value
  obtain ⟨γ⟩ := s.joined_smul_of_value hx (-1)
  have h : (-1 : ℤˣ) • x = x :=
    (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
      ⟨0, mem_univ _, γ.source⟩ ⟨1, mem_univ _, γ.target⟩
  have h' : (-1 : ℤˣ) * x = 1 * x := by rw [one_mul]; exact h
  exact absurd (mul_right_cancel h') (by decide)

/-- The space `EG` of the Borel construction is contractible and the action on it is free. -/
theorem point_contractible_free {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ContractibleSpace (Point G) ∧ ∀ (g : G) (e : Point G), g • e = e → g = 1 :=
  ⟨inferInstance, fun _ _ h => eq_one_of_smul_eq h⟩

/-- The action of a topological group on `EG` has a homotopy fixed point, the section
`[e] ↦ [e, e]` of the identity map of `EG`. -/
theorem HomotopyFixedPoint.exists_milnorJoin {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ s : HomotopyFixedPoint G (Point G),
      ∀ e, s.toFun (MilnorJoin.proj G e) = BorelConstruction.mk e e := by
  obtain ⟨s, hs, -⟩ :=
    HomotopyFixedPoint.existsUnique_of_equivariant (ContinuousMap.id (Point G)) fun _ _ => rfl
  exact ⟨s, hs⟩

/-- A homotopy fixed point need not be a fixed point: the action of `{1, -1}` on `EG` has no
fixed point, and it has a homotopy fixed point with value the vertex `1` at the base point. -/
theorem HomotopyFixedPoint.exists_value_not_fixed :
    (∀ x : Point ℤˣ, ∃ g : ℤˣ, g • x ≠ x) ∧
      ∃ s : HomotopyFixedPoint ℤˣ (Point ℤˣ),
        s.toFun (MilnorJoin.proj ℤˣ (vertex 1)) = BorelConstruction.mk (vertex 1) (vertex 1) := by
  refine ⟨fun x => ⟨-1, fun h => ?_⟩, ?_⟩
  · exact absurd (eq_one_of_smul_eq h) (by decide)
  · obtain ⟨s, hs⟩ := HomotopyFixedPoint.exists_milnorJoin (G := ℤˣ)
    exact ⟨s, hs _⟩

end Examples

section Space

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type v)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The space `EG ×_G X` carries the quotient topology of `EG × X`: a set is open exactly when
its preimage is. -/
theorem isOpen_borelSpace_iff (U : Set (borelSpace G X)) :
    IsOpen U ↔ IsOpen ((fun p : Point G × X => (BorelConstruction.mk p.1 p.2 : borelSpace G X)) ⁻¹' U) :=
  BorelConstruction.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.symm

/-- The quotient map onto the space `EG ×_G X` is open. -/
theorem isOpenQuotientMap_borelSpace :
    IsOpenQuotientMap (Y := (borelSpace G X : Type (max u v)))
      fun p : Point G × X => BorelConstruction.mk p.1 p.2 :=
  BorelConstruction.isOpenQuotientMap_mk

/-- Over a one-point space with the trivial action the space `EG ×_G pt` is `BG`. -/
theorem isHomeomorph_proj_borelSpace_punit [MulAction G PUnit.{v + 1}]
    [ContinuousSMul G PUnit.{v + 1}] :
    IsHomeomorph fun y : borelSpace G PUnit.{v + 1} => BorelConstruction.proj y := by
  have hc : Continuous (BorelConstruction.proj : borelSpace G PUnit.{v + 1} → Base G) :=
    BorelConstruction.continuous_proj
  refine ⟨hc, fun U hU => ?_, fun y y' h => ?_, fun b => ?_⟩
  · have hU' : IsOpen {e : Point G | BorelConstruction.mk e PUnit.unit ∈ U} :=
      hU.preimage (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))
    have h : (BorelConstruction.proj : borelSpace G PUnit.{v + 1} → Base G) '' U =
        MilnorJoin.proj G '' {e : Point G | BorelConstruction.mk e PUnit.unit ∈ U} := by
      ext b
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e, x, rfl⟩ := BorelConstruction.exists_rep y
        exact ⟨e, hy, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨_, he, rfl⟩
    rw [h]
    exact MilnorJoin.isOpenMap_proj _ hU'
  · obtain ⟨e, x, rfl⟩ := BorelConstruction.exists_rep y
    obtain ⟨e', x', rfl⟩ := BorelConstruction.exists_rep y'
    obtain ⟨g, hg⟩ := MilnorJoin.proj_eq_proj_iff.1 (h : MilnorJoin.proj G e = MilnorJoin.proj G e')
    exact (BorelConstruction.mk_eq_mk_iff.2 ⟨g, hg, Subsingleton.elim _ _⟩).symm
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact ⟨BorelConstruction.mk e PUnit.unit, rfl⟩

/-- Example: for `{1, -1}` acting on itself the space is connected, being the image of `EG`; it
is not the product of `BG` with the group. -/
theorem connectedSpace_borelSpace_units_int : ConnectedSpace (borelSpace ℤˣ ℤˣ) :=
  Function.Surjective.connectedSpace
    (f := fun e : Point ℤˣ => (BorelConstruction.mk e 1 : borelSpace ℤˣ ℤˣ))
    (fun y => by
      obtain ⟨e, x, rfl⟩ := BorelConstruction.exists_rep y
      exact ⟨x⁻¹ • e, BorelConstruction.mk_eq_mk_iff.2
        ⟨x, smul_inv_smul x e, by rw [smul_eq_mul, mul_one]⟩⟩)
    (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))

/-- For a topological group acting on itself the space is `EG`, by `[e, g] ↦ g⁻¹ • e`, so it is
contractible: the realisation has the homotopy type of a point and not of `G`. -/
theorem contractibleSpace_borelSpace_self : ContractibleSpace (borelSpace G G) := by
  have hc : Continuous fun p : Point G × G => p.2⁻¹ • p.1 :=
    continuous_snd.inv.smul continuous_fst
  let Φ : (borelSpace G G : Type u) ≃ₜ Point G :=
    { toFun := Quot.lift (fun p : Point G × G => p.2⁻¹ • p.1) fun p q ⟨g, h⟩ => by
        subst h
        simp [mul_smul]
      invFun := fun e => BorelConstruction.mk e 1
      left_inv := fun y => by
        obtain ⟨e, g, rfl⟩ := BorelConstruction.exists_rep y
        exact BorelConstruction.mk_eq_mk_iff.2
          ⟨g, smul_inv_smul g e, by rw [smul_eq_mul, mul_one]⟩
      right_inv := fun e => by
        show (1 : G)⁻¹ • e = e
        rw [inv_one, one_smul]
      continuous_toFun := continuous_quot_lift _ hc
      continuous_invFun := continuous_quot_mk.comp (continuous_id.prodMk continuous_const) }
  exact Φ.contractibleSpace

end Space

section Associated

universe w

open MulOpposite

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X]

/-- The Borel construction is the associated bundle of Milnor's universal bundle: there are a
principal bundle with total space `EG`, the right action `p · g = g⁻¹ • p` and projection to `BG`,
and a homeomorphism of its associated space with `EG ×_G X` that fixes the class of every pair
and commutes with the projections. -/
theorem exists_homeomorph_associatedBundle :
    ∃ (P : PrincipalBundle.{0} G (Base G)) (e : P.E ≃ₜ Point G),
      (∀ (g : G) (x : P.E), e (op g • x) = g⁻¹ • e x) ∧
      (∀ x, P.proj x = MilnorJoin.proj G (e x)) ∧
      ∃ Φ : P.BorelConstruction X ≃ₜ borelSpace G X,
        (∀ x f, Φ (PrincipalBundle.BorelConstruction.mk P (x, f)) = BorelConstruction.mk (e x) f) ∧
          ∀ y, P.associatedBundle X y = BorelConstruction.proj (Φ y) := by
  let act : MulAction Gᵐᵒᵖ (Point G) :=
    { smul := fun g x => g.unop⁻¹ • x
      one_smul := fun x => by
        show ((1 : Gᵐᵒᵖ).unop)⁻¹ • x = x
        simp
      mul_smul := fun g h x => by
        show ((g * h).unop)⁻¹ • x = g.unop⁻¹ • h.unop⁻¹ • x
        simp [mul_smul] }
  have hact : @ContinuousSMul Gᵐᵒᵖ (Point G) act.toSMul _ _ :=
    ⟨(continuous_unop.comp continuous_fst).inv.smul continuous_snd⟩
  let P : PrincipalBundle.{0} G (Base G) :=
    { E := Point G
      mulAction := act
      continuousSMul := hact
      proj := MilnorJoin.proj G
      proj_smul := fun g x => MilnorJoin.proj_eq_proj_iff.2 ⟨g.unop⁻¹, rfl⟩
      exists_trivialization := fun b => by
        obtain ⟨t, hb, ht⟩ := MilnorJoin.isPrincipalBundle_proj b
        refine ⟨t, hb, fun x hx g => ?_⟩
        show (t (g⁻¹ • x)).2 = (t x).2 * g
        rw [(ht x hx g⁻¹).2, inv_inv] }
  have hsmul : ∀ (g : G) (x : Point G), (op g • (show P.E from x) : P.E) = g⁻¹ • x := fun _ _ =>
    rfl
  refine ⟨P, Homeomorph.refl _, hsmul, fun _ => rfl, ?_⟩
  refine ⟨{ toFun := Quot.lift (fun z : Point G × X => BorelConstruction.mk z.1 z.2) ?_
            invFun := Quot.lift (fun z : Point G × X => PrincipalBundle.BorelConstruction.mk P z)
              ?_
            left_inv := fun y => by induction y using Quot.ind; rfl
            right_inv := fun y => by induction y using Quot.ind; rfl
            continuous_toFun := continuous_quot_lift _ continuous_quot_mk
            continuous_invFun := continuous_quot_lift _ continuous_coinduced_rng },
    fun _ _ => rfl, fun y => by induction y using Quot.ind; rfl⟩
  · rintro ⟨x, f⟩ _ ⟨g, rfl⟩
    exact Quot.sound ⟨g⁻¹, rfl⟩
  · rintro ⟨x, f⟩ _ ⟨g, rfl⟩
    refine Quot.sound ⟨g⁻¹, ?_⟩
    show _ = ((g⁻¹)⁻¹ • x, (g⁻¹)⁻¹ • f)
    rw [inv_inv]

end Associated

end MulAction
