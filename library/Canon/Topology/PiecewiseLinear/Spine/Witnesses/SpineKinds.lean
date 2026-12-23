/-
Points of the dual spine of a gluing and the kind of the centres of the tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.SpineSet
import Canon.Models.TetrahedralCone

/-!
# The points of the dual spine

A point of a butterfly has its largest coordinate two, three or four times: it is a point of a
region, of a triple line or the centre of its tetrahedron.  Open sets of the spine are images of
open sets of butterfly points closed under gluing.  The centre has the model of a vertex around it,
in coordinates that are affine in the barycentric ones.

This file holds proof lemmas only.
-/

noncomputable section

open Equiv Set Topology

namespace TetrahedralGluing

/-- A map of a compact space into a Hausdorff space is an open embedding on a part that it does
not fold, that is the full preimage of its image and has an open image. -/
theorem isOpenEmbedding_domRestrict_of_compact {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] {ψ : K → X} (hψ : Continuous ψ) {O : Set K}
    (hinj : InjOn ψ O) (hfull : ∀ k, ψ k ∈ ψ '' O → k ∈ O) (hopen : IsOpen (ψ '' O)) :
    IsOpenEmbedding (O.domRestrict ψ) := by
  refine .of_continuous_injective_isOpenMap (hψ.comp continuous_subtype_val)
    (fun a b h => Subtype.ext (hinj a.2 b.2 h)) fun V hV => ?_
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  have : O.domRestrict ψ '' (Subtype.val ⁻¹' W) = ψ '' O \ ψ '' Wᶜ := by
    ext x
    constructor
    · rintro ⟨⟨k, hk⟩, hkW, rfl⟩
      refine ⟨⟨k, hk, rfl⟩, fun ⟨l, hl, hlk⟩ => hl ?_⟩
      rw [hinj (hfull l ⟨k, hk, hlk.symm⟩) hk hlk]
      exact hkW
    · rintro ⟨⟨k, hk, rfl⟩, hn⟩
      exact ⟨⟨k, hk⟩, by_contra fun h => hn ⟨k, h, rfl⟩, rfl⟩
  rw [this]
  exact hopen.sdiff ((hW.isClosed_compl.isCompact.image hψ).isClosed)

/-- The smallest coordinate is attained at `d` alone. -/
def IsMinFace (d : Fin 4) (y : Fin 4 → ℝ) : Prop :=
  ∀ c, c ≠ d → y d < y c

/-- Only one coordinate can be the smallest alone. -/
theorem IsMinFace.eq {d d' : Fin 4} {y : Fin 4 → ℝ} (h : IsMinFace d y) (h' : IsMinFace d' y) :
    d = d' :=
  by_contra fun hne => lt_asymm (h d' (Ne.symm hne)) (h' d hne)

/-- The two largest coordinates are at `π 0` and `π 1` and the two others are smaller. -/
def IsSheetPoint (π : Perm (Fin 4)) (y : Fin 4 → ℝ) : Prop :=
  y (π 2) < y (π 0) ∧ y (π 3) < y (π 0) ∧ y (π 2) < y (π 1) ∧ y (π 3) < y (π 1)

/-- The coordinates are all equal, or all but a smaller one, or two exceed the two others. -/
theorem IsSpinePoint.cases {y : Fin 4 → ℝ} (h : IsSpinePoint y) :
    (∀ c c', y c = y c') ∨ (∃ d, IsMinFace d y ∧ ∀ k ≠ d, ∀ c, y c ≤ y k) ∨
      ∃ π, IsSheetPoint π y := by
  obtain ⟨a, b, hab, he, hle⟩ := h
  have key : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b := by decide +kernel
  obtain ⟨π, rfl, rfl⟩ := key a b hab
  have hall : ∀ P : Fin 4 → Prop, P (π 0) → P (π 1) → P (π 2) → P (π 3) → ∀ c, P c := by
    intro P h0 h1 h2 h3 c
    obtain ⟨i, rfl⟩ := π.surjective c
    fin_cases i <;> assumption
  have triple : ∀ d k, y k = y (π 0) → y d < y (π 0) →
      (∀ c, c = π 0 ∨ c = π 1 ∨ c = k ∨ c = d) →
      IsMinFace d y ∧ ∀ l ≠ d, ∀ c, y c ≤ y l := by
    intro d k hk hd hc
    have heq : ∀ c, c ≠ d → y c = y (π 0) := fun c hne => by
      rcases hc c with rfl | rfl | rfl | rfl
      exacts [rfl, he.symm, hk, absurd rfl hne]
    exact ⟨fun c hne => by rw [heq c hne]; exact hd, fun l hne c => by rw [heq l hne]; exact hle c⟩
  rcases (hle (π 2)).lt_or_eq with h2 | h2 <;> rcases (hle (π 3)).lt_or_eq with h3 | h3
  · exact .inr (.inr ⟨π, h2, h3, he ▸ h2, he ▸ h3⟩)
  · exact .inr (.inl ⟨π 2, triple _ _ h3 h2 (hall _ (by simp) (by simp) (by simp) (by simp))⟩)
  · exact .inr (.inl ⟨π 3, triple _ _ h2 h3 (hall _ (by simp) (by simp) (by simp) (by simp))⟩)
  · have : ∀ c, y c = y (π 0) := hall _ rfl he.symm h2 h3
    exact .inl fun c c' => (this c).trans (this c').symm

/-- A point with the smallest coordinate alone is no centre. -/
theorem IsMinFace.ne_const {d : Fin 4} {y : Fin 4 → ℝ} (h : IsMinFace d y) :
    ¬∀ c c', y c = y c' := fun hc =>
  (h (d + 1) (by fin_cases d <;> decide)).ne (hc _ _)

/-- A point of a sheet is no triple point. -/
theorem IsSheetPoint.not_isTriplePoint {π : Perm (Fin 4)} {y : Fin 4 → ℝ} (h : IsSheetPoint π y) :
    ¬IsTriplePoint y := by
  rintro ⟨d, hd⟩
  by_cases h2 : π 2 = d
  · exact absurd (hd _ (fun h3 => absurd (π.injective (h2.trans h3.symm)) (by decide)) (π 0))
      h.2.1.not_ge
  · exact absurd (hd _ h2 (π 0)) h.1.not_ge

/-- The condition of a triple point does not depend on the names of the coordinates. -/
theorem isTriplePoint_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) :
    IsTriplePoint (y ∘ e) ↔ IsTriplePoint y := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨e d, fun k hk c => by
      simpa using hd (e.symm k) (fun h => hk (by simp [← h])) (e.symm c)⟩
  · rintro ⟨d, hd⟩
    exact ⟨e.symm d, fun k hk c => hd (e k) (fun h => hk (by simp [← h])) (e c)⟩

universe u

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- The mate of a point across a face. -/
def mate (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨(G.partner (t, a)).1, relabelPoint (G.vertexMap (t, a))⁻¹ x⟩

/-- A point of a face is glued to its mate. -/
theorem glued_mate {t : τ} {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (h : (x : Fin 4 → ℝ) a = 0) : G.Glued ⟨t, x⟩ (G.mate t a x) :=
  ⟨a, h, rfl, fun c => by simp [mate]⟩

/-- A point is glued only to its mates. -/
theorem Glued.exists_eq_mate {G : TetrahedralGluing τ} {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : G.Glued p q) : ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧ q = G.mate p.1 a p.2 := by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨t, y⟩ := q
  obtain rfl : (G.partner (p.1, a)).1 = t := hq
  refine ⟨a, ha, Sigma.ext rfl (heq_of_eq ?_)⟩
  ext c
  simpa [mate] using hc ((G.vertexMap (p.1, a))⁻¹ c)

/-- The point is at the face in the tetrahedron of the face or of its partner. -/
def FaceStarPoint (f : τ × Fin 4) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  p.1 = f.1 ∧ IsMinFace f.2 p.2 ∨ p.1 = (G.partner f).1 ∧ IsMinFace (G.partner f).2 p.2

/-- A point at a face has no mate but the one across it. -/
theorem eq_of_glued_of_isMinFace {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} {d : Fin 4}
    (hp : IsMinFace d p.2) (h : G.Glued p q) :
    (p.2 : Fin 4 → ℝ) d = 0 ∧ q = G.mate p.1 d p.2 ∧ q.1 = (G.partner (p.1, d)).1 ∧
      IsMinFace (G.partner (p.1, d)).2 q.2 := by
  obtain ⟨a, ha, rfl⟩ := h.exists_eq_mate
  obtain rfl : a = d := by_contra fun hne => absurd ((hp a hne).trans_eq ha) (p.2.2.1 d).not_gt
  refine ⟨ha, rfl, rfl, fun c hc => ?_⟩
  rw [← G.vertexMap_self (p.1, a)] at hc ⊢
  simp only [mate, relabelPoint_apply, Perm.coe_inv, symm_apply_apply]
  refine hp _ fun e => hc ?_
  exact (Equiv.symm_apply_eq _).1 e

/-- The points at a face are closed under gluing. -/
theorem faceStarPoint_of_glued {f : τ × Fin 4} {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : G.Glued p q) (hp : G.FaceStarPoint f p) : G.FaceStarPoint f q := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨-, -, h3, h4⟩ := G.eq_of_glued_of_isMinFace h2 h
  · rw [h1] at h3 h4
    exact .inr ⟨h3, h4⟩
  · rw [h1, Prod.mk.eta, G.partner_partner] at h3 h4
    exact .inl ⟨h3, h4⟩

/-- A point at a face has only the image of its mate and of itself. -/
theorem eq_or_eq_mate_of_mk_eq {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} {d : Fin 4}
    (hp : IsMinFace d p.2) (h : Quot.mk G.Glued p = Quot.mk G.Glued q) :
    q = p ∨ (p.2 : Fin 4 → ℝ) d = 0 ∧ q = G.mate p.1 d p.2 := by
  refine mem_of_mk_eq (S := {r | r = p ∨ (p.2 : Fin 4 → ℝ) d = 0 ∧ r = G.mate p.1 d p.2}) ?_
    (Or.inl rfl) h
  rintro r (rfl | ⟨hd, rfl⟩) s hrs
  · obtain ⟨h0, h1, -, -⟩ := G.eq_of_glued_of_isMinFace hp hrs
    exact .inr ⟨h0, h1⟩
  · refine .inl ?_
    obtain ⟨-, -, -, hm⟩ := G.eq_of_glued_of_isMinFace hp (G.glued_mate hd)
    obtain ⟨-, h1, -, -⟩ := G.eq_of_glued_of_isMinFace hm hrs
    rw [h1]
    simp only [mate, Prod.mk.eta, G.partner_partner, G.vertexMap_partner]
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext c
    simp

/-- The condition of a triple point holds of both of two glued points. -/
theorem isTriplePoint_iff_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) :
    IsTriplePoint p.2 ↔ IsTriplePoint q.2 := by
  obtain ⟨a, -, -, hc⟩ := h
  rw [← isTriplePoint_comp (G.vertexMap (p.1, a)) (q.2 : Fin 4 → ℝ)]
  exact Eq.to_iff (congrArg IsTriplePoint (funext fun c => (hc c).symm))

/-- Butterfly points with one image in the spine have one image in the glued space. -/
theorem mk_eq_of_spineMk_eq {p q : SpinePre (τ := τ)} (h : G.spineMk p = G.spineMk q) :
    Quot.mk G.Glued p.1 = Quot.mk G.Glued q.1 :=
  congrArg Subtype.val h

/-- A condition kept by gluing is read in any representative. -/
theorem spineMk_mem_image_iff {P : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Prop}
    (hP : ∀ p q, G.Glued p q → P p → P q) (p : SpinePre (τ := τ)) :
    G.spineMk p ∈ G.spineMk '' {q | P q.1} ↔ P p.1 :=
  ⟨fun ⟨_, hq, h⟩ => mem_of_mk_eq (S := {r | P r}) (fun _ hr _ hrs => hP _ _ hrs hr) hq
    (G.mk_eq_of_spineMk_eq h), fun h => ⟨p, h, rfl⟩⟩

/-- An open condition kept by gluing cuts an open set out of the spine. -/
theorem isOpen_image_spineMk [Finite τ] {P : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Prop}
    (hP : ∀ p q, G.Glued p q → P p → P q) (hopen : IsOpen {q : SpinePre (τ := τ) | P q.1}) :
    IsOpen (G.spineMk '' {q | P q.1}) := by
  rw [← G.isQuotientMap_spineMk.isOpen_preimage]
  convert hopen using 1
  ext p
  exact G.spineMk_mem_image_iff hP p

/-- A condition on the coordinates in one tetrahedron is an open condition on points. -/
theorem isOpen_setOf_at (t : τ) {S : Set (Fin 4 → ℝ)} (hS : IsOpen S) :
    IsOpen {q : SpinePre (τ := τ) | q.1.1 = t ∧ (q.1.2 : Fin 4 → ℝ) ∈ S} := by
  have h : IsOpen {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | p.1 = t ∧ (p.2 : Fin 4 → ℝ) ∈ S} := by
    refine isOpen_sigma_iff.2 fun s => ?_
    by_cases hs : s = t
    · simp only [hs, preimage_ofPred_eq, true_and]
      exact hS.preimage continuous_subtype_val
    · simp [hs]
  exact h.preimage continuous_subtype_val

/-- Having the smallest coordinate at one place alone is an open condition. -/
theorem isOpen_isMinFace (d : Fin 4) : IsOpen {y : Fin 4 → ℝ | IsMinFace d y} := by
  simp only [IsMinFace, ofPred_forall]
  exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_apply d) (continuous_apply c)

/-- The points at a face form an open set. -/
theorem isOpen_faceStarPoint (f : τ × Fin 4) :
    IsOpen {q : SpinePre (τ := τ) | G.FaceStarPoint f q.1} :=
  (isOpen_setOf_at f.1 (isOpen_isMinFace f.2)).union
    (isOpen_setOf_at _ (isOpen_isMinFace (G.partner f).2))

/-! ### The centres -/

open SpineModel

/-- The barycentric coordinates at a point of the model of a vertex. -/
def cornerWeights (x : Fin 3 → ℝ) (c : Fin 4) : ℝ :=
  (1 - (∑ l, tetrahedronCorner c l * x l) / 4) / 4

/-- The point of the model with given barycentric coordinates. -/
def cornerPoint (y : Fin 4 → ℝ) (l : Fin 3) : ℝ :=
  -4 * ∑ c, y c * tetrahedronCorner c l

/-- The coordinates at a point are their weights up to a shift. -/
theorem cornerWeights_eq (x : Fin 3 → ℝ) (c : Fin 4) :
    cornerWeights x c = (1 + ‖x‖ / 4 - TetrahedralCone.weight c x) / 4 := by
  simp only [cornerWeights, TetrahedralCone.weight]
  ring

/-- Near the apex the coordinates are positive. -/
theorem cornerWeights_pos {x : Fin 3 → ℝ} (hx : ‖x‖ ≤ 1) (c : Fin 4) : 0 < cornerWeights x c := by
  have h : ∀ l, |x l| ≤ 1 := fun l => (norm_le_pi_norm x l).trans hx
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  fin_cases c <;> simp [cornerWeights, Fin.sum_univ_three, tetrahedronCorner] <;> linarith

/-- The coordinates sum to one. -/
theorem sum_cornerWeights (x : Fin 3 → ℝ) : ∑ c, cornerWeights x c = 1 := by
  simp [cornerWeights, Fin.sum_univ_four, Fin.sum_univ_three, tetrahedronCorner]
  ring

/-- The point with the coordinates of a point is that point. -/
theorem cornerPoint_cornerWeights (x : Fin 3 → ℝ) : cornerPoint (cornerWeights x) = x := by
  funext l
  fin_cases l <;>
    simp [cornerPoint, cornerWeights, Fin.sum_univ_four, Fin.sum_univ_three, tetrahedronCorner] <;>
    ring

/-- The coordinates of the point with given coordinates of sum one are the given ones. -/
theorem cornerWeights_cornerPoint {y : Fin 4 → ℝ} (hy : ∑ c, y c = 1) :
    cornerWeights (cornerPoint y) = y := by
  funext c
  rw [Fin.sum_univ_four] at hy
  fin_cases c <;>
    simp [cornerPoint, cornerWeights, Fin.sum_univ_four, Fin.sum_univ_three, tetrahedronCorner] <;>
    linarith

/-- The coordinates of a point of the cone attain their largest value twice. -/
theorem isSpinePoint_cornerWeights {x : Fin 3 → ℝ} (hx : x ∈ TetrahedralCone.space) :
    IsSpinePoint (cornerWeights x) := by
  obtain ⟨i, j, hij, -, -, h0, -⟩ := TetrahedralCone.exists_eq_weight hx
  have key : ∀ i j : Fin 4, i ≠ j → ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by
    decide
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := key i j hij
  refine ⟨a, b, hab, ?_, fun c => ?_⟩
  · simp [cornerWeights_eq, h0 a hai haj, h0 b hbi hbj]
  · have := TetrahedralCone.weight_nonneg hx c
    simp only [cornerWeights_eq, h0 a hai haj]
    linarith

/-- A butterfly point lies on the cone over the edges of the model. -/
theorem cornerPoint_mem {y : Fin 4 → ℝ} (h : IsSpinePoint y) :
    cornerPoint y ∈ TetrahedralCone.space := by
  obtain ⟨a, b, hab, he, hle⟩ := h
  have key : ∀ a b : Fin 4, a ≠ b →
      ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b := by decide +kernel
  obtain ⟨π, rfl, rfl⟩ := key a b hab
  refine ⟨π 2, π 3, π.injective.ne (by decide), 4 * (y (π 0) - y (π 2)), 4 * (y (π 0) - y (π 3)),
    by linarith [hle (π 2)], by linarith [hle (π 3)], funext fun l => ?_⟩
  have hs : ∑ c, tetrahedronCorner c l = 0 := by
    fin_cases l <;> simp [Fin.sum_univ_four, tetrahedronCorner]
  rw [← Equiv.sum_comp π, Fin.sum_univ_four] at hs
  simp only [cornerPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp π, Fin.sum_univ_four, ← he]
  linear_combination (-4 * y (π 0)) * hs

/-- The butterfly point at a point of the model of a vertex. -/
def vertexPre (t : τ) (x : vertexCone) : SpinePre (τ := τ) :=
  ⟨⟨t, cornerWeights x, fun c =>
      (cornerWeights_pos (mem_closedBall_zero_iff.1 (TetrahedralCone.vertexCone_eq.subset x.2).2)
        c).le, sum_cornerWeights x⟩,
    isSpinePoint_cornerWeights (TetrahedralCone.vertexCone_eq.subset x.2).1⟩

/-- The centre of a tetrahedron in the spine. -/
def spineCentre (t : τ) : G.spineSet :=
  G.spineMk (vertexPre t ⟨0, TetrahedralCone.isConeModel_vertexCone.zero_mem⟩)

variable [Finite τ]

/-- The centres are vertices of the spine. -/
theorem kind_spineCentre (t : τ) :
    IsSpinePointOfKind G.spineSet vertexCone (G.spineCentre t) := by
  have := G.t2Space_space
  have hint : ∀ x : vertexCone, ∀ c, (((vertexPre t x).1).2 : Fin 4 → ℝ) c ≠ 0 := fun x c =>
    (cornerWeights_pos (mem_closedBall_zero_iff.1 (TetrahedralCone.vertexCone_eq.subset x.2).2)
      c).ne'
  refine SpinePointKinds.kind_of_map TetrahedralCone.isConeModel_vertexCone
    (fun x => G.spineMk (vertexPre t x)) ?_ ?_ rfl ?_
  · refine G.continuous_spineMk.comp ((continuous_sigmaMk.comp
      (Continuous.subtype_mk (continuous_pi fun c => ?_) _)).subtype_mk _)
    unfold cornerWeights
    exact (continuous_const.sub ((continuous_finsetSum _ fun l _ => continuous_const.mul
      ((continuous_apply l).comp continuous_subtype_val)).div_const 4)).div_const 4
  · intro x x' h
    have e := eq_of_mk_eq_of_interior (hint x) (G.mk_eq_of_spineMk_eq h)
    have e' : cornerWeights (x : Fin 3 → ℝ) = cornerWeights x' :=
      congrArg (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) => (q.2 : Fin 4 → ℝ)) e
    exact Subtype.ext (by
      rw [← cornerPoint_cornerWeights x.1, e', cornerPoint_cornerWeights])
  · let P : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Prop :=
      fun p => p.1 = t ∧ (p.2 : Fin 4 → ℝ) ∈ {y | ‖cornerPoint y‖ < 1}
    have hpos : ∀ p, P p → ∀ c, (p.2 : Fin 4 → ℝ) c ≠ 0 := fun p hp c => by
      have h := congrFun (cornerWeights_cornerPoint (y := (p.2 : Fin 4 → ℝ)) p.2.2.2) c
      exact h ▸ (cornerWeights_pos hp.2.le c).ne'
    have hP : ∀ p q, G.Glued p q → P p → P q := fun p q h hp => by
      obtain ⟨c, hc⟩ := h.exists_eq_zero
      exact absurd hc (hpos p hp c)
    have hcont : Continuous cornerPoint := continuous_pi fun l => by
      simp only [cornerPoint]
      fun_prop
    refine Filter.mem_of_superset ((G.isOpen_image_spineMk hP (isOpen_setOf_at t
      (isOpen_lt hcont.norm continuous_const))).mem_nhds ⟨_, ⟨rfl, ?_⟩, rfl⟩) ?_
    · change ‖cornerPoint (cornerWeights 0)‖ < 1
      simp [cornerPoint_cornerWeights]
    · rintro _ ⟨⟨⟨s, y⟩, hy⟩, ⟨rfl, hn⟩, rfl⟩
      refine ⟨⟨cornerPoint y, ?_⟩, congrArg G.spineMk (Subtype.ext ?_)⟩
      · rw [TetrahedralCone.vertexCone_eq]
        exact ⟨cornerPoint_mem hy, mem_closedBall_zero_iff.2 hn.le⟩
      · exact congrArg (Sigma.mk s) (Subtype.ext (cornerWeights_cornerPoint y.2.2))

end TetrahedralGluing

end
