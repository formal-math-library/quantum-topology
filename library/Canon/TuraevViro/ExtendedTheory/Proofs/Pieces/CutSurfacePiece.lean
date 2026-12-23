/-
Pieces from cut surfaces of class C1.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece

/-!
# Pieces from cut surfaces

A surface of a bent bordism whose triangulation is of class `C¹` and which is cut through loops
and arcs, the inner division points of the arcs off the circles, is the surface of a piece
between curves stepped along the loops: the circles are full in it, and the outgoing ones are
numbered first.  So the space of the piece is the image of the projector of that surface.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_of_cutThrough`: **the piece.**
-/

open Set Function BordismB DefectTQFT TuraevViro TuraevViro.Surfaces AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open MarkedCurve

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} {n k₀ N₀ : ℕ} {ℓ : Fin n → ℝ → (N.sum M.reverse).carrier}
  {γ : Fin k₀ → ℝ → f.bendIn.carrier}
  {U : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point}
  {φ : Fin (n * N₀) → Fin U.triangulation.numVertices}
  {v : Fin k₀ → ℕ → Fin U.triangulation.numVertices}

/-- A point whose coordinates along an injection are those of a point vanishes elsewhere. -/
theorem eq_extend_of_apply_eq {p q : ℕ} {g : Fin p → Fin q} (hg : Injective g)
    {y : Fin p → ℝ} (hy : y ∈ stdSimplex ℝ (Fin p)) {z : Fin q → ℝ}
    (hz : z ∈ stdSimplex ℝ (Fin q)) (h : ∀ u, z (g u) = y u) : z = extend g y 0 := by
  classical
  funext w
  by_cases hw : ∃ u, g u = w
  · obtain ⟨u, rfl⟩ := hw
    rw [hg.extend_apply, h]
  · rw [extend_apply' _ _ _ hw, Pi.zero_apply]
    have hsum : ∑ x ∈ Finset.univ.image g, z x = 1 := by
      rw [Finset.sum_image fun a _ b _ e => hg e, Finset.sum_congr rfl fun u _ => h u]
      exact hy.2
    have hrest := Finset.sum_add_sum_compl (Finset.univ.image g) z
    rw [hsum, hz.2, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun x _ => hz.1 x] at hrest
    exact hrest w (by simpa using hw)

/-- **The piece of a cut surface.**  The surface is that of the piece, the outgoing vertices
first. -/
theorem exists_of_cutThrough (hU : U.triangulation.IsOfClass (𝓡∂ 2) 1) (hℓ : IsCircleLoops ℓ)
    (hN : 1 < N₀) (hB : (B.sum A.reverse).IsSteppedAlong ℓ N₀)
    (hcut : IsCutThrough U ℓ γ N₀ φ v)
    (hap : ∀ i a, 0 < a → a < N₀ → v i a ∉ range φ) :
    ∃ P : Piece A B f, P.surface = U := by
  classical
  obtain ⟨h, hB'⟩ := id hB
  let g : Fin (B.sum A.reverse).triangulation.numVertices → Fin U.triangulation.numVertices :=
    fun u => φ (Fin.cast h.symm u)
  have hg : StrictMono g := fun a b hab => hcut.strictMono hab
  have hgc : ∀ x, g (Fin.cast h x) = φ x := fun x => congrArg φ (Fin.ext rfl)
  have hmem : ∀ s, s.image g ∈ U.triangulation.faces ↔
      s ∈ (B.sum A.reverse).triangulation.faces := by
    intro s
    constructor
    · intro hs
      have hrange : ∀ x ∈ s.image g, x ∈ range φ := fun x hx => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
        exact mem_range_self _
      rcases hcut.full _ hs (fun x hx => Or.inl (hrange x hx)) with h1 | ⟨i, a, ha, e⟩ |
          ⟨j, a, ha, e⟩
      · rw [Finset.card_image_of_injective _ hg.injective] at h1
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
        exact (B.sum A.reverse).triangulation.singleton_mem u
      · rcases Nat.eq_zero_or_pos a with rfl | h0
        · exact absurd (hrange _ (e ▸ by simp : v i 1 ∈ s.image g)) (hap i 1 one_pos hN)
        · exact absurd (hrange _ (e ▸ by simp : v i a ∈ s.image g)) (hap i a h0 ha)
      · rw [← hgc, ← hgc] at e
        have hs' : s = {Fin.cast h (finProdFinEquiv (j, ⟨a, ha⟩)),
            Fin.cast h (finProdFinEquiv (j, ⟨(a + 1) % N₀,
              Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩))} :=
          Finset.image_injective hg.injective (e.trans (by simp))
        exact hs' ▸ (hB' j a ha).2.1
    · intro hs
      obtain ⟨y, -, hy, -⟩ := TriangulationB.exists_barycentre
        (T := (B.sum A.reverse).triangulation) hs
      obtain ⟨j, a, ha, t, -, hyt, -⟩ := hB.exists_step h hℓ (by omega) y
      refine U.triangulation.down_closed _ (hcut.circle j a ha).2.1 _ (fun x hx => ?_)
        (((B.sum A.reverse).triangulation.nonempty_of_mem _ hs).image g)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      have hpos := hy u hu
      rw [hyt] at hpos
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← hgc, hg.injective.eq_iff]
        at hne
      simp [hne.1, hne.2] at hpos
  have hpt : ∀ (y : (B.sum A.reverse).triangulation.complex.stdRealization)
      (y' : U.triangulation.complex.stdRealization),
      (y' : Fin U.triangulation.numVertices → ℝ) = extend g y.1 0 →
      U.triangulation.toHomeomorph y' =
        f.bendIn.outCollar (⟨0, le_rfl⟩, (B.sum A.reverse).triangulation.toHomeomorph y) := by
    intro y y' he
    obtain ⟨hx, hxe⟩ := hB.isCirclePoint_map h hℓ (by omega) hcut y
    refine (congrArg _ (Subtype.ext ?_)).trans hxe
    refine he.trans (eq_extend_of_apply_eq hg.injective
      ((B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2)
      (U.triangulation.complex.realization_subset_stdSimplex hx) fun u => ?_).symm
    exact map_apply_injective hg.injective _ u
  let g₁ : Fin B.triangulation.numVertices → Fin U.triangulation.numVertices :=
    fun x => g (inlV (T₂ := A.triangulation) x)
  let g₀ : Fin A.triangulation.numVertices → Fin U.triangulation.numVertices :=
    fun x => g (inrV (T₁ := B.triangulation) x)
  let P : Piece A B f :=
    { T := U.triangulation
      isOfClass := hU
      ι₀ := g₀
      ι₁ := g₁
      strictMono₀ := hg.comp strictMono_inrV
      strictMono₁ := hg.comp strictMono_inlV
      mem_iff₀ := fun s => by
        show s.image (g ∘ inrV) ∈ _ ↔ _
        refine (iff_of_eq (congrArg (· ∈ U.triangulation.faces) (Finset.image_image (f := inrV)
          (g := g) (s := s)).symm)).trans ?_
        exact (hmem _).trans (image_inrV_mem (T₁ := B.triangulation) (t := s))
      mem_iff₁ := fun s => by
        show s.image (g ∘ inlV) ∈ _ ↔ _
        refine (iff_of_eq (congrArg (· ∈ U.triangulation.faces) (Finset.image_image (f := inlV)
          (g := g) (s := s)).symm)).trans ?_
        exact (hmem _).trans (image_inlV_mem (T₂ := A.triangulation) (t := s))
      ne := fun a b e => inlV_ne_inrV b a (hg.injective e).symm
      notMem := fun a b hab => by
        let t₀ : Finset (Fin (B.sum A.reverse).triangulation.numVertices) :=
          {inrV (T₁ := B.triangulation) a, inlV (T₂ := A.triangulation) b}
        have hs : t₀ ∈ (B.triangulation.sum A.triangulation).faces := (hmem t₀).1 (by
          have e : t₀.image g = {g₀ a, g₁ b} :=
            (Finset.image_insert ..).trans (congrArg _ (Finset.image_singleton ..))
          rwa [e])
        rcases mem_sum_faces.1 hs with ⟨t, -, e⟩ | ⟨t, -, e⟩
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.1
            (e.ge (Finset.mem_insert_self _ _))
          exact inlV_ne_inrV x a hx
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.1
            (e.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact inlV_ne_inrV b x hx.symm
      apply₀ := fun y y' hy => by
        obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
          (T' := (B.sum A.reverse).triangulation) (strictMono_inrV (T₁ := B.triangulation)).injective
          (fun s hs => image_inrV_mem.2 hs) y
        have he := eq_extend_of_apply_eq (g := g₀) (hg.injective.comp strictMono_inrV.injective)
          (A.triangulation.complex.realization_subset_stdSimplex y.2)
          (U.triangulation.complex.realization_subset_stdSimplex y'.2) hy
        have hza : ∀ u, z.1 (inrV u) = y.1 u := fun u =>
          (congrFun hz _).trans (strictMono_inrV.injective.extend_apply _ _ u)
        refine (hpt z y' (eq_extend_of_apply_eq hg.injective
          ((B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex z.2)
          (U.triangulation.complex.realization_subset_stdSimplex y'.2) fun u => ?_)).trans
          ((congrArg (fun x => f.bendIn.outCollar (_, x)) (sum_apply_inrV y z hza)).trans ?_)
        swap
        · show f.inCollar _ = f.inCollar _
          rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
          rfl
        rcases exists_inlV_or_inrV u with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · refine ((congrFun he _).trans (extend_apply' _ _ _ fun ⟨x, hx⟩ =>
            inlV_ne_inrV b x (hg.injective hx).symm)).trans ((congrFun hz _).trans ?_).symm
          exact extend_apply' _ _ _ fun ⟨x, hx⟩ => inlV_ne_inrV b x hx.symm
        · exact (hy a).trans (hza a).symm
      apply₁ := fun y y' hy => by
        obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
          (T' := (B.sum A.reverse).triangulation) (strictMono_inlV (T₂ := A.triangulation)).injective
          (fun s hs => image_inlV_mem.2 hs) y
        have he := eq_extend_of_apply_eq (g := g₁) (hg.injective.comp strictMono_inlV.injective)
          (B.triangulation.complex.realization_subset_stdSimplex y.2)
          (U.triangulation.complex.realization_subset_stdSimplex y'.2) hy
        have hza : ∀ u, z.1 (inlV u) = y.1 u := fun u =>
          (congrFun hz _).trans (strictMono_inlV.injective.extend_apply _ _ u)
        refine (hpt z y' (eq_extend_of_apply_eq hg.injective
          ((B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex z.2)
          (U.triangulation.complex.realization_subset_stdSimplex y'.2) fun u => ?_)).trans
          ((congrArg (fun x => f.bendIn.outCollar (_, x)) (sum_apply_inlV y z hza)).trans ?_)
        swap
        · show f.outCollar _ = f.outCollar _
          rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
          rfl
        rcases exists_inlV_or_inrV u with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · exact (hy b).trans (hza b).symm
        · refine ((congrFun he _).trans (extend_apply' _ _ _ fun ⟨x, hx⟩ =>
            inlV_ne_inrV x a (hg.injective hx))).trans ((congrFun hz _).trans ?_).symm
          exact extend_apply' _ _ _ fun ⟨x, hx⟩ => inlV_ne_inrV x a hx
      out_lt_in := fun u x => hg (inlV_lt_inrV x u) }
  -- the two surfaces with this triangulation have one closure
  refine ⟨P, ?_⟩
  have hmk := fun a => (P.surface_spec U rfl).2.2.2.2 a
  have key : ∀ (S : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point)
      (hS : S.triangulation = P.T),
      (∀ a, S.marked a = Fin.cast (congrArg TriangulationB.numVertices hS).symm
        (P.bend.ι₁ ((B.sum A.reverse).mark a))) → S = U := by
    obtain ⟨K, sm, mk, hK, E⟩ := U
    rintro ⟨K', sm', mk', hK', E'⟩ hS hm
    dsimp only at hS hm hmk
    obtain rfl : K' = K := hS
    obtain rfl : mk' = mk := funext fun a => (hm a).trans (hmk a).symm
    obtain rfl : E' = E := ShortProofs.TuraevViro.subsingleton_discClosure.elim _ _
    rfl
  exact key P.surface P.surface_triangulation
    (P.surface_spec _ P.surface_triangulation).2.2.2.2

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
