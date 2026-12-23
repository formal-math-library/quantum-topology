/-
Tests for meridian disks and cut-systems of a handlebody.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Links2.MeridianSystem
import Canon.Lemmas.Links2.MeridianSystem.Models
import Canon.Lemmas.Links2.ThreeManifold.HopfDiscs
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Manifold3.HeegaardDiagram
import Canon.Published2.BoundingDiscs.Sanity
import Canon.Published2.MeridianSystem
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for cut-systems of a handlebody

The meridians above the holes of the standard handlebody of genus `g` represent a cut-system. On the
solid torus the meridians on the two sides of the axis represent the same one, unless there are
distinguished disks between them. The two meridians about a hole of the handlebody of genus two
represent none, as their classes are dependent. Representatives of cut-systems of the two sides of a
Heegaard splitting are a Heegaard diagram.
-/

namespace Published2.MeridianSystemTests

open BoundingDiscs Manifold3 Manifold3.WeakReducibilityTest MeridianSystem
open Set Metric Function Topology FloerAnalysis.Surgery
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ}
  {B D Δ : Set M}

/-- The curves that bound a meridian disk are those on the boundary surface that bound a disc in
the interior. -/
theorem exists_isMeridianDisk_iff {α : Set M} (hB : IsClosed B) :
    (∃ D, IsMeridianDisk B D α) ↔ α ⊆ frontier B ∧ BoundsDiscIn (interior B) α := by
  constructor
  · rintro ⟨D, hD, hDB, rfl⟩
    exact ⟨inter_subset_right, (BoundingDiscsTests.boundsDiscIn_interior_iff hB
      inter_subset_right).2 ⟨D, hDB, hD, rfl⟩⟩
  · rintro ⟨hα, h⟩
    obtain ⟨D, hDB, hD, h'⟩ := (BoundingDiscsTests.boundsDiscIn_interior_iff hB hα).1 h
    exact ⟨D, hD, hDB, h'⟩

/-- An essential disc is a meridian disk whose curve bounds no disc in the boundary surface. -/
theorem isEssentialDiscIn_iff : IsEssentialDiscIn B D ↔ IsMeridianDisk B D (D ∩ frontier B) ∧
    ¬ Surface.BoundsDisk (X := ↥(frontier B)) (Subtype.val ⁻¹' D) :=
  ⟨fun h => ⟨⟨h.1, h.2.1, rfl⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩

/-- A parametrisation of a meridian curve extends over the disk. -/
theorem exists_extension [T2Space M] {a : Circle → M} (ha : IsEmbedding a)
    (h : IsMeridianDisk B D (range a)) : ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧
      range F ⊆ B ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ frontier B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a u := by
  obtain ⟨⟨f, ⟨U, -, hBU, hf⟩, hinj, -, rfl, hfa⟩, hDB, hfr⟩ := h
  have hcont := hf.continuousOn.mono hBU
  have hsub : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 u.norm_coe.le
  have hfc : Continuous fun u : Circle => f u :=
    hcont.comp_continuous continuous_subtype_val hsub
  have hi : IsEmbedding fun u : Circle => f u := (hfc.isClosedEmbedding fun u v huv =>
    Circle.ext (hinj (hsub u) (hsub v) huv)).isEmbedding
  have hr : range a = range fun u : Circle => f u := by
    rw [← hfa]
    ext x
    exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩,
      fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, hu⟩⟩
  let θ : Circle ≃ₜ Circle :=
    (ha.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hi.toHomeomorph.symm
  have hθ : ∀ u : Circle, f (θ u) = a u := fun u =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (ha.toHomeomorph u)))
  let h (e : Circle ≃ₜ Circle) : ℂ → ℂ := extend (fun u : Circle => (u : ℂ)) (fun u => (e u : ℂ)) 0
  have hh : ∀ (e : Circle ≃ₜ Circle) (u : Circle), h e u = e u := fun e u =>
    Subtype.val_injective.extend_apply _ _ u
  have hc : ∀ e, ContinuousOn (h e) (sphere 0 1) := fun e =>
    continuousOn_iff_continuous_domRestrict.2 <| by
      have he : Continuous fun u : Circle => (e u : ℂ) := continuous_subtype_val.comp e.continuous
      rw [← funext (hh e)] at he
      exact he
  have hm : ∀ e, MapsTo (h e) (sphere 0 1) (sphere 0 1) := fun e z hz => by
    rw [hh e ⟨z, hz⟩]
    exact (e ⟨z, hz⟩).2
  have hinv : ∀ z, Jordan.circleCone (h θ.symm) (Jordan.circleCone (h θ) z) = z :=
    Jordan.circleCone_circleCone (hm θ) fun z hz => by
      rw [hh θ ⟨z, hz⟩, hh]
      exact congrArg Subtype.val (θ.symm_apply_apply ⟨z, hz⟩)
  have hball : ∀ z : closedBall (0 : ℂ) 1, Jordan.circleCone (h θ) z ∈ closedBall (0 : ℂ) 1 :=
    fun z => by
      rw [mem_closedBall_zero_iff, Jordan.norm_circleCone (hm θ)]
      exact mem_closedBall_zero_iff.1 z.2
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun z => f (Jordan.circleCone (h θ) z), ?_, ?_, fun z => ?_, ?_⟩
  · exact ((hcont.comp_continuous ((Jordan.continuous_circleCone (hc θ) (hm θ)).comp
      continuous_subtype_val) hball).isClosedEmbedding fun z w hzw => Subtype.ext <| by
        rw [← hinv z, hinj (hball z) (hball w) hzw, hinv]).isEmbedding
  · rintro _ ⟨z, rfl⟩
    exact hDB (mem_image_of_mem f (hball z))
  · rw [← Jordan.norm_circleCone (hm θ), ← mem_sphere_zero_iff_norm]
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hfa.superset (hfr.subset ⟨mem_image_of_mem f (hball z), hz⟩)
      exact hinj (sphere_subset_closedBall hw) (hball z) hwz ▸ hw
    · exact fun hz => (hfr.superset (hfa.subset (mem_image_of_mem f hz))).2
  · rintro z u hzu
    show f (Jordan.circleCone (h θ) z) = a u
    rw [hzu, Jordan.circleCone_of_mem_sphere _ (mem_sphere_zero_iff_norm.2 u.norm_coe), hh, hθ]

end General

section CutSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ}
  {B : Set M} {Δ : Set (frontier B)}

/-- Independence of the classes means that the curves together do not separate the surface. -/
theorem isCollection_range_iff {α : Fin g → Set (frontier B)} :
    IsCollection g B Δ (range α) ↔ Surface.IsOfType (frontier B) g 0 0 ∧
      (∀ i, (∃ D, IsMeridianDisk B D ((↑) '' α i)) ∧ Disjoint (α i) Δ) ∧
      (Pairwise fun i j => Disjoint (α i) (α j)) ∧ IsConnected (⋃ i, α i)ᶜ :=
  Links.MeridianSystem.isCollection_range_iff

/-- There are `g` curves. -/
theorem ncard_eq {s : Set (Set (frontier B))} (h : IsCollection g B Δ s) : s.ncard = g := by
  obtain ⟨-, c, rfl, -, hd, -⟩ := h
  have hi : Injective fun i => range (c i) := fun i j (hij : range (c i) = range (c j)) => by
    by_contra hne
    have h1 : Disjoint (range (c i)) (range (c j)) := hd hne
    exact (range_nonempty (c i)).ne_empty (disjoint_self.1 (hij.symm ▸ h1))
  rw [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- No curve meets a distinguished disk. -/
theorem disjoint_sUnion {s : Set (Set (frontier B))} (h : IsCollection g B Δ s) :
    Disjoint (⋃₀ s) Δ := by
  obtain ⟨-, c, rfl, hc, -⟩ := h
  exact disjoint_sUnion_left.2 (forall_mem_range.2 fun i => (hc i).2.2)

/-- What the curves of a collection, parametrised by the circle, satisfy in the manifold. -/
theorem isCollection_spec [T2Space M] {γ : Fin g → Circle → frontier B}
    (hγ : ∀ i, IsEmbedding (γ i)) (h : IsCollection g B Δ (range fun i => range (γ i))) :
    (Pairwise fun i j => Disjoint (range fun u => (γ i u : M)) (range fun u => (γ j u : M))) ∧
      (∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ B ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ frontier B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u) ∧
      IsConnected (frontier B \ ⋃ i, range fun u => (γ i u : M)) := by
  obtain ⟨-, hα, hd, hconn⟩ := isCollection_range_iff.1 h
  have hr : ∀ i, range (fun u => (γ i u : M)) = (↑) '' range (γ i) := fun i => range_comp _ _
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · show Disjoint _ _
    rw [hr, hr]
    exact (disjoint_image_iff Subtype.val_injective).2 (hd hij)
  · obtain ⟨D, hD⟩ := (hα i).1
    exact exists_extension (IsEmbedding.subtypeVal.comp (hγ i)) ((hr i).symm ▸ hD)
  · have h1 := hconn.image _ continuous_subtype_val.continuousOn
    rwa [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      image_iUnion, iUnion_congr fun i => (hr i).symm] at h1

/-- Representatives of cut-systems of the two sides of a Heegaard splitting form a Heegaard
diagram. -/
theorem isHeegaardDiagram [IsManifold (𝓡 3) ∞ M] [T2Space M] {H₁ H₂ : Set M}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) {α : Fin g → Circle → frontier H₁}
    {β : Fin g → Circle → frontier H₂} (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i))
    (h₁ : IsCollection g H₁ ∅ (range fun i => range (α i)))
    (h₂ : IsCollection g H₂ ∅ (range fun i => range (β i))) :
    IsHeegaardDiagram g H₁ H₂ (fun i u => α i u) fun i u => β i u := by
  obtain ⟨hd₁, hF₁, hc₁⟩ := isCollection_spec hα h₁
  obtain ⟨hd₂, hF₂, hc₂⟩ := isCollection_spec hβ h₂
  refine ⟨h.isHeegaardSplitting, fun i => IsEmbedding.subtypeVal.comp (hα i),
    fun i => IsEmbedding.subtypeVal.comp (hβ i),
    fun i => range_subset_iff.2 fun u => h.inter_eq_frontier_fst.superset (α i u).2,
    fun i => range_subset_iff.2 fun u => h.inter_eq_frontier_snd.superset (β i u).2, hd₁, hd₂,
    fun i => ?_, fun i => ?_, ?_, ?_⟩
  · obtain ⟨F, hF, hFB, hfr, hFa⟩ := hF₁ i
    exact ⟨F, hF, hFB, fun z => by rw [← hfr, ← h.inter_eq_frontier_fst, mem_inter_iff,
      and_iff_right (hFB ⟨z, rfl⟩)], hFa⟩
  · obtain ⟨F, hF, hFB, hfr, hFa⟩ := hF₂ i
    exact ⟨F, hF, hFB, fun z => by rw [← hfr, ← h.inter_eq_frontier_snd, mem_inter_iff,
      and_iff_left (hFB ⟨z, rfl⟩)], hFa⟩
  · rw [h.inter_eq_frontier_fst]
    exact hc₁
  · rw [h.inter_eq_frontier_snd]
    exact hc₂

end CutSystem

section Examples

variable {g : ℕ}

/-- The flat unit disc is a meridian disk of the unit ball. -/
theorem isMeridianDisk_ball :
    IsMeridianDisk (closedBall 0 1) (flat 0 0 '' closedBall 0 1) (flat 0 0 '' sphere 0 1) :=
  ⟨HopfDiscs.isSmoothDisc_flat 0 0, flat_sphere.2,
    by rw [frontier_closedBall _ one_ne_zero, flat_sphere.1]⟩

/-- It is no meridian disk of the outside of the ball. -/
theorem not_isMeridianDisk_outside :
    ¬ IsMeridianDisk (ball 0 1)ᶜ (flat 0 0 '' closedBall 0 1) (flat 0 0 '' sphere 0 1) :=
  fun h => h.2.1 ⟨0, by simp, by ext i; fin_cases i <;> simp [flat, param]⟩
    (mem_ball_self one_pos)

/-- It is no meridian disk of a bigger ball, whose boundary it does not reach. -/
theorem not_isMeridianDisk_inner :
    ¬ IsMeridianDisk (closedBall 0 2) (flat 0 0 '' closedBall 0 1) (flat 0 0 '' sphere 0 1) := by
  rintro ⟨-, -, h⟩
  have h1 := h.superset (mem_image_of_mem _ (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1))
  rw [frontier_closedBall _ two_ne_zero] at h1
  have h2 := mem_closedBall_zero_iff.1 (flat_sphere.2 h1.1)
  rw [mem_sphere_zero_iff_norm.1 h1.2] at h2
  norm_num at h2

/-- The ball has the empty cut-system only. -/
theorem card_ball (Δ : Set (frontier (closedBall (0 : E3) 1))) :
    Nat.card (CutSystem 0 (closedBall (0 : E3) 1) Δ) = 1 := by
  have hS : Surface.IsOfType (frontier (closedBall (0 : E3) 1)) 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr
      ((frontier_closedBall _ one_ne_zero).trans Surface.standard_zero_eq_sphere.symm))
  have h0 : IsCollection 0 (closedBall (0 : E3) 1) Δ ∅ :=
    ⟨hS, Fin.elim0, range_eq_empty _ |>.symm, fun i => i.elim0, fun i => i.elim0,
      linearIndependent_empty_type⟩
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Quotient.inductionOn₂ x y ?_⟩,
    ⟨Quotient.mk _ ⟨∅, h0⟩⟩⟩
  rintro ⟨_, -, c, rfl, -⟩ ⟨_, -, d, rfl, -⟩
  congr 2
  rw [range_eq_empty, range_eq_empty]

/-- The meridians above the holes of the standard handlebody of genus `g` represent a cut-system
when they miss the distinguished disks, and so do the meridians below the holes. -/
theorem isCollection_standard {Δ : Set (frontier (smoothHandlebody g))}
    (hΔ : ∀ q ∈ Δ, ∀ i : Fin g, q.1 0 ≠ -1 + (2 * (i : ℝ) + 1) / g) :
    IsCollection g (smoothHandlebody g) Δ
        (range fun i : Fin g => {q | q.1 0 = -1 + (2 * (i : ℝ) + 1) / g ∧ 0 < q.1 1}) ∧
      IsCollection g (smoothHandlebody g) Δ
        (range fun i : Fin g => {q | q.1 0 = -1 + (2 * (i : ℝ) + 1) / g ∧ q.1 1 < 0}) := by
  have hS := Links.MeridianSystem.isOfType_frontier g
  constructor
  · obtain ⟨c, hr, hc, hd, hli⟩ := Links.MeridianSystem.exists_standard_curves g
    exact ⟨hS, c, congrArg range (funext fun i => (hr i).symm), fun i => ⟨(hc i).1, (hc i).2,
      disjoint_right.2 fun q hq hqi => hΔ q hq i ((hr i).subset hqi).1⟩, hd, hli⟩
  · obtain ⟨c, hr, hc, hd, hli⟩ := Links.MeridianSystem.exists_reflected_curves g
    exact ⟨hS, c, congrArg range (funext fun i => (hr i).symm), fun i => ⟨(hc i).1, (hc i).2,
      disjoint_right.2 fun q hq hqi => hΔ q hq i ((hr i).subset hqi).1⟩, hd, hli⟩

/-- The meridian on each side of the axis of the standard solid torus represents a cut-system when
it misses the distinguished disks. -/
theorem isCollection_solidTorus {Δ : Set (frontier (smoothHandlebody 1))}
    (hΔ : ∀ q ∈ Δ, q.1 0 ≠ 0) :
    IsCollection 1 (smoothHandlebody 1) Δ {{q | q.1 0 = 0 ∧ 0 < q.1 1}} ∧
      IsCollection 1 (smoothHandlebody 1) Δ {{q | q.1 0 = 0 ∧ q.1 1 < 0}} := by
  simpa using isCollection_standard (g := 1) (Δ := Δ) fun q hq i => by simpa using hΔ q hq

/-- The number of curves is the genus of the handlebody. -/
theorem eq_genus {k : ℕ} {Δ : Set (frontier (smoothHandlebody g))}
    {s : Set (Set (frontier (smoothHandlebody g)))}
    (h : IsCollection k (smoothHandlebody g) Δ s) : k = g :=
  h.1.genus_eq (Links.MeridianSystem.isOfType_frontier g)

/-- Without distinguished disks the meridians on the two sides of the axis of the standard solid
torus are the same cut-system. -/
theorem mk_eq_mk_solidTorus :
    ∃ (h₁ : IsCollection 1 (smoothHandlebody 1) ∅ {{q | q.1 0 = 0 ∧ 0 < q.1 1}})
      (h₂ : IsCollection 1 (smoothHandlebody 1) ∅ {{q | q.1 0 = 0 ∧ q.1 1 < 0}}),
      (Quotient.mk _ ⟨_, h₁⟩ : CutSystem 1 (smoothHandlebody 1) ∅) = Quotient.mk _ ⟨_, h₂⟩ := by
  obtain ⟨h₁, h₂⟩ := isCollection_solidTorus (Δ := ∅) fun q hq => hq.elim
  have hG : ∀ t, Links.MeridianSystem.turn t ∈ Homeomorph.fixing ∅ := fun t x hx => hx.elim
  exact ⟨h₁, h₂, Quotient.sound ⟨⟨_, hG Real.pi⟩,
    Links.MeridianSystem.isotopicThrough_turn hG Real.pi,
    image_singleton.trans (congrArg _ Links.MeridianSystem.turn_pi_image)⟩⟩

/-- With distinguished disks between them on both ways round the axis, they are different. -/
theorem mk_ne_mk_solidTorus {Δ : Set (frontier (smoothHandlebody 1))}
    (hΔ : {q | q.1 1 = 0 ∧ q.1 0 ^ 2 = 1 / 9} ⊆ Δ) (hd : ∀ q ∈ Δ, q.1 0 ≠ 0) :
    ∃ (h₁ : IsCollection 1 (smoothHandlebody 1) Δ {{q | q.1 0 = 0 ∧ 0 < q.1 1}})
      (h₂ : IsCollection 1 (smoothHandlebody 1) Δ {{q | q.1 0 = 0 ∧ q.1 1 < 0}}),
      (Quotient.mk _ ⟨_, h₁⟩ : CutSystem 1 (smoothHandlebody 1) Δ) ≠ Quotient.mk _ ⟨_, h₂⟩ := by
  obtain ⟨h₁, h₂⟩ := isCollection_solidTorus hd
  refine ⟨h₁, h₂, fun h => ?_⟩
  obtain ⟨f, hf, him⟩ := Quotient.exact h
  exact Links.MeridianSystem.image_ne_of_fixed hΔ hf
    (singleton_injective (image_singleton.symm.trans him))

/-- The curves above and below a hole of the standard handlebody of genus two are disjoint meridian
curves, but their classes are dependent: they represent no cut-system. -/
theorem not_isCollection_pair {s : Set (Set (frontier (smoothHandlebody 2)))}
    (hs : s = {{q | q.1 0 = 1 / 2 ∧ 0 < q.1 1}, {q | q.1 0 = 1 / 2 ∧ q.1 1 < 0}}) :
    (∀ α ∈ s, ∃ D, IsMeridianDisk (smoothHandlebody 2) D ((↑) '' α)) ∧ s.PairwiseDisjoint id ∧
      ¬ IsCollection 2 (smoothHandlebody 2) ∅ s := by
  subst hs
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · obtain ⟨c, hr, hc, -⟩ := Links.MeridianSystem.exists_standard_curves 2
      have h1 := (hc 1).2
      rw [hr] at h1
      norm_num at h1 ⊢
      exact h1
    · obtain ⟨c, hr, hc, -⟩ := Links.MeridianSystem.exists_reflected_curves 2
      have h1 := (hc 1).2
      rw [hr] at h1
      norm_num at h1 ⊢
      exact h1
  · refine pairwiseDisjoint_insert.2 ⟨pairwiseDisjoint_singleton _ _, ?_⟩
    rintro _ rfl -
    exact disjoint_left.2 fun q hq hq' => lt_asymm hq.2 hq'.2
  · rintro ⟨hS, c, hs, hc, hd, hli⟩
    have hconn := (Links.AttachingCircles.linearIndependent_curveClass_iff_of_isEmbedding hS
      (fun i => (hc i).1) hd).1 hli
    rw [← sUnion_range, ← hs, sUnion_pair] at hconn
    -- the first coordinate takes the value one half on the surface at these curves only
    have hmem : ∀ {q : E3}, q ∈ frontier (smoothHandlebody 2) ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
        (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36)) :=
      fun {q} => by
        rw [frontier_smoothHandlebody]
        show q 2 ^ 2 = Surface.StandardModel.profile 2 (q 0) (q 1) ↔ _
        norm_num [Surface.StandardModel.profile, Fin.prod_univ_two]
    let p (t : ℝ) (ht : t ^ 2 = 1) : frontier (smoothHandlebody 2) :=
      ⟨!₂[t, 0, 0], hmem.2 (by simp [ht])⟩
    obtain ⟨q, hq, h0⟩ := hconn.isPreconnected.intermediate_value (f := fun q => q.1 0)
      (show p (-1) (by norm_num) ∈ _ by simp [p]) (show p 1 (by norm_num) ∈ _ by simp [p])
      (Continuous.continuousOn (by fun_prop)) (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num [p])
    have h0' : q.1 0 = 1 / 2 := h0
    have h1 : q.1 1 = 0 := le_antisymm (not_lt.1 fun h => hq (Or.inl ⟨h0', h⟩))
      (not_lt.1 fun h => hq (Or.inr ⟨h0', h⟩))
    have h2 := hmem.1 q.2
    rw [h0', h1] at h2
    nlinarith [sq_nonneg (q.1 2)]

/-- The outermost circle of the standard solid torus runs once round the axis.  So it bounds no disk
of the solid torus, and it represents no cut-system. -/
theorem not_isCollection_longitude : ¬ IsCollection 1 (smoothHandlebody 1) ∅
    {{q | q.1 2 = 0 ∧ 1 / 9 < q.1 0 ^ 2 + q.1 1 ^ 2}} := by
  rintro ⟨-, c, hs, hc, -⟩
  obtain ⟨D, hD⟩ := (hc 0).2.1
  obtain ⟨F, hF, hFB, -, hFc⟩ := exists_extension (IsEmbedding.subtypeVal.comp (hc 0).1)
    ((range_comp _ _).symm ▸ hD)
  obtain ⟨θ, hθ⟩ := Links.AttachingCircles.exists_homeomorph_comp_eq (hc 0).1
    Links.MeridianSystem.isEmbedding_longitude
    ((hs.superset (mem_range_self 0)).trans Links.MeridianSystem.range_longitude.symm)
  -- the angle about the axis on the disk
  let φ : C(closedBall (0 : ℂ) 1, Circle) := Links.MeridianSystem.axisAngle.comp
    ⟨fun z => ⟨F z, hFB ⟨z, rfl⟩⟩, hF.continuous.subtype_mk _⟩
  have hφ : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → φ z = θ u := fun z u hz => by
    have h1 : F z = Links.MeridianSystem.longitude (θ u) :=
      (hFc z u hz).trans (congrArg Subtype.val (hθ u).symm)
    rw [← Links.MeridianSystem.axisAngle_longitude (θ u) (h1 ▸ hFB ⟨z, rfl⟩)]
    exact congrArg Links.MeridianSystem.axisAngle (Subtype.ext h1)
  have hn := Circle.degree_eq_zero_iff_nullhomotopic.2
    (Circle.nullhomotopic_of_extends_closedBall φ)
  rw [show φ.comp Circle.toClosedBall = (θ : C(Circle, Circle)) from
    ContinuousMap.ext fun u => hφ _ u rfl] at hn
  rcases Circle.degree_homeomorph θ with h | h <;> omega

end Examples

end Published2.MeridianSystemTests
