/-
Shears along the outgoing ends of triangulated bordisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Extension
import Canon.Lemmas.Triangulation.RealizationSupport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Mollify
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Straighten

/-!
# One shear for all triangulations with a given end

A triangulation of a curve is straightened by a shear along its edges, and smoothed families on
these edges shear every triangulation with the straightened curve as outgoing end back to the
given triangulation there.  The shear of a larger triangulation restricts to the shears of the
parts embedded in it, so exact gluings stay exact.

## Main definitions

* `TuraevViro.Surfaces.pushFamily`: families carried along an injection of vertices.

## Main results

* `TuraevViro.Surfaces.shearMap_push`: shears commute with extension by zero.
* `TuraevViro.Surfaces.exists_straightening_families`: the straightening with smoothed families.
* `TuraevViro.Surfaces.exists_endShear`: the shear at an outgoing end.
-/

open Function Set AbstractSimplicialComplex DefectTQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace TuraevViro.Surfaces

/-- An injection of vertices extends the barycentric coordinates by zero. -/
theorem map_eq_extend {V W : Type*} [Fintype V] [Fintype W] {g : V → W} (hg : Injective g)
    (x : stdSimplex ℝ V) : (stdSimplex.map g x : W → ℝ) = extend g (x : V → ℝ) 0 := by
  classical
  funext w
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hw : ∃ u, g u = w
  · obtain ⟨u, rfl⟩ := hw
    rw [hg.extend_apply, Finset.sum_eq_single u
      (fun c hc hne => absurd (hg (Finset.mem_filter.1 hc).2) hne) (by simp)]
  · rw [extend_apply' _ _ _ hw]
    exact Finset.sum_eq_zero fun c hc => absurd ⟨c, (Finset.mem_filter.1 hc).2⟩ hw

section Push

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {g : V → W}

open Classical in
/-- Families on pairs of vertices carried along `g`; other pairs have the identity. -/
def pushFamily (g : V → W) (F : V × V → ℝ → ℝ → ℝ) (q : W × W) : ℝ → ℝ → ℝ :=
  if h : ∃ p, Prod.map g g p = q then F h.choose else fun _ s => s

omit [DecidableEq V] [DecidableEq W] in
/-- The carried family at a carried pair. -/
theorem pushFamily_map (hg : Injective g) (F : V × V → ℝ → ℝ → ℝ) (p : V × V) :
    pushFamily g F (Prod.map g g p) = F p := by
  have h : ∃ p', Prod.map g g p' = Prod.map g g p := ⟨p, rfl⟩
  rw [pushFamily, dif_pos h]
  exact congrArg F (hg.prodMap hg h.choose_spec)

/-- **Shears commute with extension by zero** along an injection of vertices. -/
theorem shearMap_push (hg : Injective g) {E : Finset (V × V)} {F : V × V → ℝ → ℝ → ℝ}
    {G : W × W → ℝ → ℝ → ℝ} (hFG : ∀ p ∈ E, G (Prod.map g g p) = F p) (y : V → ℝ) :
    shearMap (E.image (Prod.map g g)) G (extend g y 0) = extend g (shearMap E F y) 0 := by
  have hcoef : ∀ p ∈ E, shearCoeff (G (Prod.map g g p)) (g p.1) (g p.2) (extend g y 0) =
      shearCoeff (F p) p.1 p.2 y := fun p hp => by
    simp only [shearCoeff, hFG p hp, hg.extend_apply]
  funext v
  rw [shearMap, Finset.sum_image (hg.prodMap hg).injOn]
  by_cases hv : ∃ u, g u = v
  · obtain ⟨u, rfl⟩ := hv
    simp only [Pi.add_apply, Finset.sum_apply, hg.extend_apply, shearMap]
    refine congrArg (y u + ·) (Finset.sum_congr rfl fun p hp => ?_)
    show shearCoeff (G (Prod.map g g p)) (g p.1) (g p.2) (extend g y 0) * _ = _
    rw [hcoef p hp]
    simp [Pi.single_apply, hg.eq_iff]
  · simp only [Pi.add_apply, Finset.sum_apply, extend_apply' _ _ _ hv]
    refine add_eq_left.2 (Finset.sum_eq_zero fun p _ => ?_)
    have h₁ : v ≠ g p.1 := fun e => hv ⟨p.1, e.symm⟩
    have h₂ : v ≠ g p.2 := fun e => hv ⟨p.2, e.symm⟩
    simp [h₁, h₂]

omit [DecidableEq V] in
/-- A shear is carried along an injection whose simplices come from simplices. -/
theorem IsShear.push {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex W}
    {E : Finset (V × V)} {F : V × V → ℝ → ℝ → ℝ} (h : IsShear K E F) [Fintype V]
    (hg : Injective g) (hmem : ∀ b : Finset V, b.image g ∈ K'.faces → b ∈ K.faces) :
    IsShear K' (E.image (Prod.map g g)) (pushFamily g F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun s hs q hq q' hq' h₁ h₂ h₃ h₄ => ?_⟩
  any_goals
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    first
      | exact hg.ne (h.ne p hp)
      | (rw [pushFamily_map hg]; exact h.continuous p hp)
      | (rw [pushFamily_map hg]; exact h.map_zero p hp)
      | (rw [pushFamily_map hg]; exact h.map_one p hp)
      | (rw [pushFamily_map hg]; exact h.strictMonoOn p hp)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hq'
  have hb := hmem (Finset.univ.filter fun v => g v ∈ s) ((K'.isRelLowerSet_faces hs).2
    (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hv).2)
    ⟨_, Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨Finset.mem_univ p.1, h₁⟩)⟩)
  exact congrArg (Prod.map g g) (h.unique _ hb p hp p' hp'
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₃⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₄⟩))

end Push

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
  [IsManifold (𝓡 1) 1 X]

/-- **Straightening with smoothed families**: a shear by families which are of class `C¹` with
positive derivative off height zero carries the triangulation to one of class `C¹`. -/
theorem exists_straightening_families (hX : HasRegularArcs X) (T : TriangulationB X) :
    ∃ (F : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ → ℝ)
      (eb : T.complex.stdRealization ≃ₜ T.complex.stdRealization),
      IsShear T.complex (edges T) F ∧
      (∀ p ∈ edges T, ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry (F p)) (r, s) ∧
        HasDerivAt (F p r) D s) ∧
      (∀ y, (eb y : Fin T.numVertices → ℝ) = shearMap (edges T) F y) ∧
      (reparametrise T eb.symm).IsOfClass (𝓡 1) 1 := by
  classical
  obtain ⟨h, eb, hSb, heb, hC1⟩ := exists_straightening hX T
  have hsm : ∀ p : edges T, ∃ F, IsNarrow F ∧ EqOn (F 0) (h p) I := fun p =>
    exists_narrow
      ((hSb.continuous p.1 p.2).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
      (hSb.strictMonoOn p.1 p.2 0 (by simp)) (hSb.map_zero p.1 p.2 0) (hSb.map_one p.1 p.2 0)
  choose F hF hFh using hsm
  let F' : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ → ℝ := fun p =>
    if hp : p ∈ edges T then F ⟨p, hp⟩ else fun _ s => s
  have hF' : ∀ p (hp : p ∈ edges T), F' p = F ⟨p, hp⟩ := fun p hp => dif_pos hp
  have hS : IsShear T.complex (edges T) F' := {
    ne := hSb.ne
    continuous := fun p hp => hF' p hp ▸ (hF ⟨p, hp⟩).continuous
    map_zero := fun p hp => hF' p hp ▸ (hF ⟨p, hp⟩).map_zero
    map_one := fun p hp => hF' p hp ▸ (hF ⟨p, hp⟩).map_one
    strictMonoOn := fun p hp r _ => hF' p hp ▸ ((hF ⟨p, hp⟩).strictMono r).strictMonoOn _
    unique := hSb.unique }
  refine ⟨F', eb, hS, fun p hp => hF' p hp ▸ (hF ⟨p, hp⟩).regular, fun y => ?_, hC1⟩
  rw [heb]
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  rcases exists_edge_of_card hs with ⟨a, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [hSb.map_eq_self hys fun q hq h₁ h₂ => hSb.ne q hq (by
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂]),
      hS.map_eq_self hys fun q hq h₁ h₂ => hSb.ne q hq (by
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])]
  · rw [hSb.map_eq hs hys hp (by simp) (by simp), hS.map_eq hs hys hp (by simp) (by simp)]
    -- on an edge the height is zero, where the two families are equal
    have hsum : (y : Fin T.numVertices → ℝ) p.1 + (y : Fin T.numVertices → ℝ) p.2 = 1 := by
      have h1 := hys.1.2
      rwa [Fintype.sum_eq_add p.1 p.2 (hSb.ne p hp) fun w hw => hys.2 w (by simpa using hw)]
        at h1
    have hI : (y : Fin T.numVertices → ℝ) p.2 ∈ I :=
      ⟨hys.1.1 _, by linarith [hys.1.1 p.1]⟩
    congr 2
    simp only [shearCoeff, hsum, sub_self, div_one, one_mul, hF' p hp, hFh ⟨p, hp⟩ hI]

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {T₀ : TriangulationB M.carrier}

open Classical in
/-- **The shear at the outgoing end.**  Read through the carried shear, a triangulation whose
outgoing end is the straightened triangulation cuts this end as the given one. -/
theorem exists_endShear {Tb : TriangulationB N.carrier}
    {eb : Tb.complex.stdRealization ≃ₜ Tb.complex.stdRealization}
    {E : Finset (Fin Tb.numVertices × Fin Tb.numVertices)}
    {F : Fin Tb.numVertices × Fin Tb.numVertices → ℝ → ℝ → ℝ} (hS : IsShear Tb.complex E F)
    (heb : ∀ y, (eb y : Fin Tb.numVertices → ℝ) = shearMap E F y)
    (A : FullEndsTriangulation W T₀ (reparametrise Tb eb.symm)) :
    ∃ e : A.T.complex.stdRealization ≃ₜ A.T.complex.stdRealization,
      IsShear A.T.complex (E.image (Prod.map A.ι₁ A.ι₁)) (pushFamily A.ι₁ F) ∧
      (∀ y, (e y : Fin A.T.numVertices → ℝ) =
        shearMap (E.image (Prod.map A.ι₁ A.ι₁)) (pushFamily A.ι₁ F) y) ∧
      ∀ y : Tb.complex.stdRealization, ∃ hy : (stdSimplex.map A.ι₁ ⟨y,
          Tb.complex.realization_subset_stdSimplex y.2⟩ : Fin A.T.numVertices → ℝ) ∈
            A.T.complex.stdRealization,
        A.T.toHomeomorph (e ⟨_, hy⟩) = W.outEnd (Tb.toHomeomorph y) := by
  have hi := A.strictMono₁.injective
  have hS' := hS.push (K' := A.T.complex) hi fun b hb => (A.mem_iff₁ b).1 hb
  obtain ⟨e, he⟩ := hS'.exists_homeomorph
  refine ⟨e, hS', he, fun y => ?_⟩
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hi
    (fun s hs => (A.mem_iff₁ s).2 hs) y
  have hy := (map_eq_extend hi ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩).trans hy'.symm
  refine ⟨(congrArg (· ∈ A.T.complex.stdRealization) hy).mpr y'.2, ?_⟩
  rw [A.apply₁ (eb y) (e ⟨_, _⟩) fun v => ?_]
  · show W.outEnd (Tb.toHomeomorph (eb.symm (eb y))) = _
    rw [eb.symm_apply_apply]
  · rw [he]
    dsimp only
    rw [map_eq_extend hi, shearMap_push hi (fun p _ => pushFamily_map hi F p), hi.extend_apply, heb]
    rfl

end TuraevViro.Surfaces
