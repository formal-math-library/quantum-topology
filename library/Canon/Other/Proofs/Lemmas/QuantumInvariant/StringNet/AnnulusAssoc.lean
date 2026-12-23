import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusIsotopy

/-!
# Stacking of annulus graphs is associative

The two stacks of three graphs differ by a piecewise linear change of radius and by the numbering
of their vertices and edges.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- The change of radius that carries a stack on the right to the stack on the left. -/
def regroupRadius (r : ℝ) : ℝ := max (innerRadius r) (max (r - 3 / 8) (4 * r - 6))

/-- It is a change of radius. -/
theorem isRadiusChange_regroupRadius : IsRadiusChange regroupRadius :=
  ⟨isRadiusChange_innerRadius.continuous.max
      ((continuous_id.sub continuous_const).max ((continuous_const.mul continuous_id).sub
        continuous_const)),
    fun a b h => max_lt_max (isRadiusChange_innerRadius.strictMono h)
      (max_lt_max (by linarith) (by linarith)),
    by norm_num [regroupRadius, innerRadius]⟩

/-- It fixes the two circles, is the inner change up to `29/16` and undoes the outer change
beyond `15/8`. -/
theorem regroupRadius_eq :
    regroupRadius 1 = 1 ∧ regroupRadius 2 = 2 ∧
      (∀ r, 1 ≤ r → r ≤ 29 / 16 → regroupRadius r = innerRadius r) ∧
      (∀ r, 3 / 2 ≤ r → r ≤ 2 → regroupRadius (outerRadius r) = r) := by
  refine ⟨by norm_num [regroupRadius, innerRadius], by norm_num [regroupRadius, innerRadius],
    fun r h1 h2 => max_eq_left ?_, fun r h1 h2 => ?_⟩
  · rcases le_total r ((r + 5 / 2) / 3) with h | h
    · rw [innerRadius, min_eq_left h]
      exact max_le (by linarith) (by linarith)
    · rw [innerRadius, min_eq_right h]
      exact max_le (by linarith) (by linarith)
  · have h : outerRadius r = (r + 6) / 4 := min_eq_right (by linarith)
    rw [regroupRadius, h, innerRadius, min_eq_right (by linarith),
      max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
    ring

/-- Regrouping a squeezed pushed radius. -/
theorem regroupRadius_outerRadius_innerRadius {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    regroupRadius (outerRadius (innerRadius r)) = innerRadius (outerRadius r) := by
  have ho : ∀ x : ℝ, 1 ≤ x → outerRadius x = (x + 6) / 4 := fun x hx =>
    min_eq_right (by linarith)
  rcases le_total r (5 / 4) with h | h
  · rw [innerRadius, min_eq_left (by linarith), ho r hr.1]
    exact regroupRadius_eq.2.2.1 _ (by linarith [hr.1]) (by linarith)
  · rw [show innerRadius r = (r + 5 / 2) / 3 from min_eq_right (by linarith),
      ho _ (by linarith [hr.1]), ho r hr.1, innerRadius, min_eq_right (by linarith [hr.1]),
      regroupRadius, innerRadius, min_eq_right (by linarith [hr.1]),
      max_eq_right (le_max_of_le_left (by linarith [hr.1])), max_eq_left (by linarith [hr.2])]
    ring

/-- Regrouping a doubly squeezed radius. -/
theorem regroupRadius_outerRadius_outerRadius {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    regroupRadius (outerRadius (outerRadius r)) = outerRadius r :=
  regroupRadius_eq.2.2.2 _ (le_trans (by norm_num) (outerRadius_mem.1 hr).1)
    (outerRadius_mem.1 hr).2

/-- The regrouping of the index types of three parts and two families of junctions. -/
def regroupEquiv (A B H W X : Type) :
    (A ⊕ Σ _ : Unit, (B ⊕ Σ _ : Unit, H) ⊕ Σ _ : Unit, X) ⊕ (Σ _ : Unit, W) ≃
      (((A ⊕ Σ _ : Unit, B) ⊕ Σ _ : Unit, W) ⊕ Σ _ : Unit, H) ⊕ Σ _ : Unit, X where
  toFun
    | .inl (.inl a) => .inl (.inl (.inl (.inl a)))
    | .inl (.inr ⟨_, .inl (.inl b)⟩) => .inl (.inl (.inl (.inr ⟨(), b⟩)))
    | .inl (.inr ⟨_, .inl (.inr ⟨_, h⟩)⟩) => .inl (.inr ⟨(), h⟩)
    | .inl (.inr ⟨_, .inr ⟨_, x⟩⟩) => .inr ⟨(), x⟩
    | .inr ⟨_, w⟩ => .inl (.inl (.inr ⟨(), w⟩))
  invFun
    | .inl (.inl (.inl (.inl a))) => .inl (.inl a)
    | .inl (.inl (.inl (.inr ⟨_, b⟩))) => .inl (.inr ⟨(), .inl (.inl b)⟩)
    | .inl (.inr ⟨_, h⟩) => .inl (.inr ⟨(), .inl (.inr ⟨(), h⟩)⟩)
    | .inr ⟨_, x⟩ => .inl (.inr ⟨(), .inr ⟨(), x⟩⟩)
    | .inl (.inl (.inr ⟨_, w⟩)) => .inr ⟨(), w⟩
  left_inv := by rintro ((a | ⟨⟨⟩, ((b | ⟨⟨⟩, h⟩) | ⟨⟨⟩, x⟩)⟩) | ⟨⟨⟩, w⟩) <;> rfl
  right_inv := by rintro (((((a | ⟨⟨⟩, b⟩) | ⟨⟨⟩, w⟩)) | ⟨⟨⟩, h⟩) | ⟨⟨⟩, x⟩) <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two equal colours read along equal lists are equal read along the composite. -/
theorem exists_eqToHom_trans {L₁ L₂ L₃ : List (TangleEnd C)} {φ₁ : 𝟙_ C ⟶ endsObject id L₁}
    {φ₂ : 𝟙_ C ⟶ endsObject id L₂} {φ₃ : 𝟙_ C ⟶ endsObject id L₃}
    (h : ∃ he : L₁ = L₂, φ₁ ≫ eqToHom (congrArg (endsObject id) he) = φ₂)
    (h' : ∃ he : L₂ = L₃, φ₂ ≫ eqToHom (congrArg (endsObject id) he) = φ₃) :
    ∃ he : L₁ = L₃, φ₁ ≫ eqToHom (congrArg (endsObject id) he) = φ₃ := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, by simp⟩

/-- Reading along equal lists backwards. -/
theorem exists_eqToHom_symm {L₁ L₂ : List (TangleEnd C)} {φ₁ : 𝟙_ C ⟶ endsObject id L₁}
    {φ₂ : 𝟙_ C ⟶ endsObject id L₂}
    (h : ∃ he : L₁ = L₂, φ₁ ≫ eqToHom (congrArg (endsObject id) he) = φ₂) :
    ∃ he : L₂ = L₁, φ₂ ≫ eqToHom (congrArg (endsObject id) he) = φ₁ := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simp⟩

/-- A colour equal to that of a vertex is equal to that of the same vertex named otherwise. -/
theorem exists_eqToHom_congr {T : Type*} [TopologicalSpace T] {B : BoundaryValue T C}
    {D : GraphData B}
    {w w' : Fin D.numVertices} (h : w' = w) {L : List (TangleEnd C)}
    {φ : 𝟙_ C ⟶ endsObject id L}
    (hex : ∃ he : L = D.ends w,
      φ ≫ eqToHom (congrArg (endsObject id) he) = D.vertexColour w) :
    ∃ he : L = D.ends w',
      φ ≫ eqToHom (congrArg (endsObject id) he) = D.vertexColour w' := by
  subst h
  exact hex

variable [PivotalCategory C] {V W X Y : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
  (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))
  (H : ColouredGraph SurfaceOrientation.plane annulus (annulusValue X Y))

namespace Stack

/-- The vertices of the stack on the right as those of the stack on the left. -/
def regroupPlace : Fin (stackData G (stackGraph F H)).numVertices ≃
    Fin (stackData (stackGraph G F) H).numVertices :=
  (place G (stackGraph F H)).symm.trans
    ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sigmaCongrRight fun _ => (place F H).symm)) (Equiv.refl _)).trans
      ((regroupEquiv _ _ _ _ _).trans
        ((Equiv.sumCongr (Equiv.sumCongr (place G F) (Equiv.refl _)) (Equiv.refl _)).trans
          (place (stackGraph G F) H))))

/-- The edges of the stack on the right as those of the stack on the left. -/
def regroupArc : Fin (stackData G (stackGraph F H)).numEdges ≃
    Fin (stackData (stackGraph G F) H).numEdges :=
  (arc G (stackGraph F H)).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (((Equiv.uniqueSigma _).trans (arc F H).symm))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma _).symm)
            (Equiv.uniqueSigma _)).trans
          ((Equiv.sumCongr (arc G F) (Equiv.uniqueSigma _).symm).trans
            (arc (stackGraph G F) H)))))

theorem regroupPlace_inner (p : Fin G.numVertices) :
    regroupPlace G F H (innerVertex G (stackGraph F H) p) =
      innerVertex (stackGraph G F) H (innerVertex G F p) := by
  simp only [regroupPlace]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem regroupPlace_middle (p : Fin F.numVertices) :
    regroupPlace G F H (outerVertex G (stackGraph F H) (innerVertex F H p)) =
      innerVertex (stackGraph G F) H (outerVertex G F p) := by
  simp only [regroupPlace]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.sigmaCongrRight_apply]
  erw [Equiv.symm_apply_apply]
  rfl

theorem regroupPlace_outer (p : Fin H.numVertices) :
    regroupPlace G F H (outerVertex G (stackGraph F H) (outerVertex F H p)) =
      outerVertex (stackGraph G F) H p := by
  simp only [regroupPlace]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.sigmaCongrRight_apply]
  erw [Equiv.symm_apply_apply]
  rfl

theorem regroupPlace_firstJunction (x : Fin W.size) :
    regroupPlace G F H (junction G (stackGraph F H) x) =
      innerVertex (stackGraph G F) H (junction G F x) := by
  simp only [regroupPlace]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem regroupPlace_secondJunction (x : Fin X.size) :
    regroupPlace G F H (outerVertex G (stackGraph F H) (junction F H x)) =
      junction (stackGraph G F) H x := by
  simp only [regroupPlace]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.sigmaCongrRight_apply]
  erw [Equiv.symm_apply_apply]
  rfl

theorem regroupArc_inner (e : Fin G.numEdges) :
    regroupArc G F H (innerEdge G (stackGraph F H) e) =
      innerEdge (stackGraph G F) H (innerEdge G F e) := by
  simp only [regroupArc]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem regroupArc_middle (e : Fin F.numEdges) :
    regroupArc G F H (outerEdge G (stackGraph F H) (innerEdge F H e)) =
      innerEdge (stackGraph G F) H (outerEdge G F e) := by
  simp only [regroupArc]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.uniqueSigma_apply]
  erw [Equiv.symm_apply_apply]
  rfl

theorem regroupArc_outer (e : Fin H.numEdges) :
    regroupArc G F H (outerEdge G (stackGraph F H) (outerEdge F H e)) =
      outerEdge (stackGraph G F) H e := by
  simp only [regroupArc]
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.uniqueSigma_apply]
  erw [Equiv.symm_apply_apply]
  rfl

theorem innerLeg_stack (x : Fin X.size) :
    innerLeg (stackGraph G F) x = outerEdge G F (F.leg ((annulusEnd W X).symm (.inr x))) := by
  refine ((stackGraph G F).existsUnique_leg _).unique ((stackGraph G F).target_leg _) ?_
  rcases outer_cases G F (F.leg ((annulusEnd W X).symm (.inr x))) with
    ⟨y, -, hy, -, -⟩ | ⟨-, ⟨v, hv, -⟩ | ⟨y, hy, ht⟩, -⟩
  · exact absurd ((annulusEnd W X).symm.injective
      (Sum.inr_injective ((F.target_leg _).symm.trans hy))) (by simp)
  · exact absurd ((F.target_leg _).symm.trans hv) (by simp)
  · obtain rfl : x = y := by
      simpa using (annulusEnd W X).symm.injective
        (Sum.inr_injective ((F.target_leg _).symm.trans hy))
    exact ht

theorem outerLeg_stack (x : Fin W.size) :
    outerLeg (stackGraph F H) x = innerEdge F H (F.leg ((annulusEnd W X).symm (.inl x))) := by
  refine ((stackGraph F H).existsUnique_leg _).unique ((stackGraph F H).target_leg _) ?_
  rcases inner_cases F H (F.leg ((annulusEnd W X).symm (.inl x))) with
    ⟨y, -, hy, -, -⟩ | ⟨-, ⟨v, hv, -⟩ | ⟨y, hy, ht⟩, -⟩
  · exact absurd ((annulusEnd W X).symm.injective
      (Sum.inr_injective ((F.target_leg _).symm.trans hy))) (by simp)
  · exact absurd ((F.target_leg _).symm.trans hv) (by simp)
  · obtain rfl : x = y := by
      simpa using (annulusEnd W X).symm.injective
        (Sum.inr_injective ((F.target_leg _).symm.trans hy))
    exact ht

theorem vertex_regroup (v : Fin (stackData G (stackGraph F H)).numVertices) :
    (stackData (stackGraph G F) H).vertex (regroupPlace G F H v) =
      radialMap regroupRadius ((stackData G (stackGraph F H)).vertex v) := by
  obtain ⟨-, -, hlow, hhigh⟩ := regroupRadius_eq
  rcases exists_place G (stackGraph F H) v with ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
  · simp only [regroupPlace_inner, vertex_inner]
    refine (radialMap_congr (hlow _ ?_ ?_)).symm <;>
      rw [norm_radialMap isRadiusChange_innerRadius]
    · exact (innerRadius_mem.2.1 (G.vertex_mem_annulus p)).1.le
    · exact (innerRadius_mem.2.1 (G.vertex_mem_annulus p)).2.le.trans (by norm_num)
  · rcases exists_place F H q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · simp only [regroupPlace_middle, vertex_inner, vertex_outer]
      have hp := F.vertex_mem_annulus p
      rw [radialMap_radialMap isRadiusChange_outerRadius,
        radialMap_radialMap isRadiusChange_outerRadius,
        radialMap_radialMap isRadiusChange_innerRadius]
      exact radialMap_congr (regroupRadius_outerRadius_innerRadius ⟨hp.1.le, hp.2.le⟩).symm
    · simp only [regroupPlace_outer, vertex_outer]
      have hp := H.vertex_mem_annulus p
      rw [radialMap_radialMap isRadiusChange_outerRadius,
        radialMap_radialMap isRadiusChange_outerRadius]
      exact radialMap_congr (regroupRadius_outerRadius_outerRadius ⟨hp.1.le, hp.2.le⟩).symm
    · simp only [regroupPlace_secondJunction, vertex_junction, vertex_outer]
      rw [radialMap_radialMap isRadiusChange_outerRadius,
        radialMap_annulusPoint _ _ (by norm_num), Function.comp_apply,
        hhigh _ (by norm_num) (by norm_num)]
      norm_num
  · simp only [regroupPlace_firstJunction, vertex_inner, vertex_junction]
    exact (radialMap_congr (hlow _ (by rw [norm_annulusPoint _ (by norm_num)]; norm_num)
      (by rw [norm_annulusPoint _ (by norm_num)]; norm_num))).symm

theorem edge_regroup (e : Fin (stackData G (stackGraph F H)).numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (stackData (stackGraph G F) H).edge (regroupArc G F H e) t =
      radialMap regroupRadius ((stackData G (stackGraph F H)).edge e t) := by
  obtain ⟨-, -, hlow, hhigh⟩ := regroupRadius_eq
  have hline : ∀ (u : Circle) (τ : ℝ), 3 / 16 ≤ τ → τ ≤ 1 →
      radialMap regroupRadius (annulusPoint u τ) = radialMap innerRadius (annulusPoint u τ) :=
    fun u τ h h' => radialMap_congr (hlow _ (by rw [norm_annulusPoint _ (by linarith)]; linarith)
      (by rw [norm_annulusPoint _ (by linarith)]; linarith))
  have h2t : t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun h => ⟨by linarith [ht.1], by linarith⟩
  have hG : ∀ (f : Fin G.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      radialMap innerRadius (radialMap innerRadius (G.edge f s)) =
        radialMap regroupRadius (radialMap innerRadius (G.edge f s)) := fun f s hs => by
    have hn := innerRadius_mem.1 (G.edge_mem_closedAnnulus f hs)
    refine (radialMap_congr (hlow _ ?_ ?_)).symm <;>
      rw [norm_radialMap isRadiusChange_innerRadius]
    · exact hn.1
    · exact hn.2.trans (by norm_num)
  have hF : ∀ (f : Fin F.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      radialMap innerRadius (radialMap outerRadius (F.edge f s)) =
        radialMap regroupRadius (radialMap outerRadius (radialMap innerRadius (F.edge f s))) :=
    fun f s hs => by
    rw [radialMap_radialMap isRadiusChange_outerRadius,
      radialMap_radialMap isRadiusChange_outerRadius,
      radialMap_radialMap isRadiusChange_innerRadius]
    exact radialMap_congr
      (regroupRadius_outerRadius_innerRadius (F.edge_mem_closedAnnulus f hs)).symm
  have hH : ∀ (f : Fin H.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → radialMap outerRadius (H.edge f s) =
      radialMap regroupRadius (radialMap outerRadius (radialMap outerRadius (H.edge f s))) :=
    fun f s hs => by
    rw [radialMap_radialMap isRadiusChange_outerRadius,
      radialMap_radialMap isRadiusChange_outerRadius]
    exact radialMap_congr
      (regroupRadius_outerRadius_outerRadius (H.edge_mem_closedAnnulus f hs)).symm
  have hback : ∀ (u : Circle) (τ : ℝ), 0 ≤ τ → τ ≤ 1 / 2 → annulusPoint u τ =
      radialMap regroupRadius (radialMap outerRadius (annulusPoint u τ)) := fun u τ h h' => by
    rw [radialMap_radialMap isRadiusChange_outerRadius, radialMap_annulusPoint _ _ (by linarith),
      Function.comp_apply, hhigh _ (by linarith) (by linarith), sub_sub_cancel]
  rcases exists_arc G (stackGraph F H) e with ⟨f, rfl⟩ | ⟨q, rfl⟩
  · -- edges of the first graph
    have hne : ∀ x, innerEdge G F f ≠ innerLeg (stackGraph G F) x := fun x => by
      rw [innerLeg_stack]; simp [innerEdge, outerEdge]
    rw [regroupArc_inner, edge_inner_of_ne (stackGraph G F) H hne ht]
    by_cases hf : ∃ x, f = innerLeg G x
    · obtain ⟨x, rfl⟩ := hf
      rw [edge_innerLeg G F x ht, edge_innerLeg G (stackGraph F H) x ht]
      split_ifs with h
      · exact hG _ _ (h2t h)
      · exact (hline _ _ (by linarith [ht.2]) (by linarith [ht.1])).symm
    · rw [edge_inner_of_ne G F (not_exists.1 hf) ht,
        edge_inner_of_ne G (stackGraph F H) (not_exists.1 hf) ht]
      exact hG f t ht
  rcases exists_arc F H q with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · -- edges of the second graph
    rw [regroupArc_middle]
    rcases outer_cases G F f with ⟨x, rfl, -, -, hedge⟩ | ⟨hne, -, hedge⟩
    · have hq : innerEdge F H (outerLeg F x) = outerLeg (stackGraph F H) x :=
        (outerLeg_stack F H x).symm
      have hno : ∀ y, outerEdge G F (outerLeg F x) ≠ innerLeg (stackGraph G F) y := fun y h => by
        rw [innerLeg_stack] at h
        have h' : outerLeg F x = F.leg ((annulusEnd W X).symm (.inr y)) := by
          simpa [outerEdge] using h
        simpa using (annulusEnd W X).symm.injective (Sum.inr_injective
          ((F.target_leg _).symm.trans ((congrArg F.target h').trans (F.target_leg _))))
      have hno' : ∀ y, outerLeg F x ≠ innerLeg F y := fun y h => by
        simpa using (annulusEnd W X).symm.injective (Sum.inr_injective
          ((F.target_leg _).symm.trans ((congrArg F.target h).trans (F.target_leg _))))
      rw [edge_inner_of_ne (stackGraph G F) H hno ht]
      show radialMap innerRadius ((stackData G F).edge _ t) = _
      rw [hedge t ht, hq, edge_outerLeg G (stackGraph F H) x ht, ← hq]
      split_ifs with h
      · show _ = radialMap regroupRadius (radialMap outerRadius ((stackData F H).edge _ (2 * t)))
        rw [edge_inner_of_ne F H hno' (h2t h)]
        exact hF _ _ (h2t h)
      · exact (hline _ _ (by linarith [not_le.1 h]) (by linarith [ht.2])).symm
    · have hq : ∀ y, innerEdge F H f ≠ outerLeg (stackGraph F H) y := fun y h => by
        rw [outerLeg_stack] at h
        exact hne y (by simpa [innerEdge, outerLeg] using h)
      rw [edge_outer_of_ne G (stackGraph F H) hq ht]
      show _ = radialMap regroupRadius (radialMap outerRadius ((stackData F H).edge _ t))
      by_cases hf : ∃ y, f = innerLeg F y
      · obtain ⟨y, rfl⟩ := hf
        have hl : outerEdge G F (innerLeg F y) = innerLeg (stackGraph G F) y :=
          (innerLeg_stack G F y).symm
        rw [hl, edge_innerLeg (stackGraph G F) H y ht, ← hl, edge_innerLeg F H y ht]
        split_ifs with h
        · show radialMap innerRadius ((stackData G F).edge _ (2 * t)) = _
          rw [hedge _ (h2t h)]
          exact hF _ _ (h2t h)
        · exact hback _ _ (by linarith [ht.2]) (by linarith [not_le.1 h])
      · have hl : ∀ y, outerEdge G F f ≠ innerLeg (stackGraph G F) y := fun y h => by
          rw [innerLeg_stack] at h
          exact hf ⟨y, by simpa [outerEdge, innerLeg] using h⟩
        rw [edge_inner_of_ne (stackGraph G F) H hl ht, edge_inner_of_ne F H (not_exists.1 hf) ht]
        show radialMap innerRadius ((stackData G F).edge _ t) = _
        rw [hedge t ht]
        exact hF f t ht
  · -- edges of the third graph
    have hq : ∀ y, outerEdge F H f ≠ outerLeg (stackGraph F H) y := fun y => by
      rw [outerLeg_stack]; simp [innerEdge, outerEdge]
    rw [regroupArc_outer, edge_outer_of_ne G (stackGraph F H) hq ht]
    show _ = radialMap regroupRadius (radialMap outerRadius ((stackData F H).edge _ t))
    by_cases hf : ∃ y, f = outerLeg H y
    · obtain ⟨y, rfl⟩ := hf
      rw [edge_outerLeg (stackGraph G F) H y ht, edge_outerLeg F H y ht]
      split_ifs with h
      · exact hH _ _ (h2t h)
      · exact hback _ _ (by linarith [not_le.1 h]) (by linarith [ht.2])
    · rw [edge_outer_of_ne (stackGraph G F) H (not_exists.1 hf) ht,
        edge_outer_of_ne F H (not_exists.1 hf) ht]
      exact hH f t ht

/-- The stack on the right, moved, is a renumbering of the stack on the left. -/
def regroup : ((stackGraph G (stackGraph F H)).mapRadial isRadiusChange_regroupRadius
      regroupRadius_eq.1 regroupRadius_eq.2.1).toGraphData.Reindexing
    (stackGraph (stackGraph G F) H).toGraphData where
  vertexEquiv := regroupPlace G F H
  edgeEquiv := regroupArc G F H
  vertex_eq := vertex_regroup G F H
  edge_eq e := fun t ht => edge_regroup G F H e ht
  colour_eq e := by
    show (stackData (stackGraph G F) H).colour (regroupArc G F H e) =
      (stackData G (stackGraph F H)).colour e
    rcases exists_arc G (stackGraph F H) e with ⟨f, rfl⟩ | ⟨q, rfl⟩
    · simp only [regroupArc_inner, colour_inner]
    rcases exists_arc F H q with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · simp only [regroupArc_middle, colour_inner, colour_outer]
    · simp only [regroupArc_outer, colour_outer]
  halfEdges_eq v := by
    show (stackData (stackGraph G F) H).halfEdges (regroupPlace G F H v) =
      ((stackData G (stackGraph F H)).halfEdges v).map fun a => (regroupArc G F H a.1, a.2)
    rcases exists_place G (stackGraph F H) v with ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · simp [regroupPlace_inner, halfEdges_inner, regroupArc_inner]
    · rcases exists_place F H q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
      · simp [regroupPlace_middle, halfEdges_inner, halfEdges_outer, regroupArc_middle]
      · simp [regroupPlace_outer, halfEdges_outer, regroupArc_outer]
      · simp [regroupPlace_secondJunction, halfEdges_junction, halfEdges_outer, innerLeg_stack,
          regroupArc_middle, regroupArc_outer]
        rfl
    · simp [regroupPlace_firstJunction, halfEdges_inner, halfEdges_junction, outerLeg_stack,
        regroupArc_middle, regroupArc_inner]
      rfl
  vertexColour_eq v := by
    show ∃ he : (stackData G (stackGraph F H)).ends v =
        (stackData (stackGraph G F) H).ends (regroupPlace G F H v), _
    rcases exists_place G (stackGraph F H) v with ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact exists_eqToHom_congr (regroupPlace_inner G F H p)
        (exists_eqToHom_trans (exists_eqToHom_symm (vertexColour_inner G (stackGraph F H) p))
          (exists_eqToHom_trans (vertexColour_inner G F p)
            (vertexColour_inner (stackGraph G F) H _)))
    · refine exists_eqToHom_trans
        (exists_eqToHom_symm (vertexColour_outer G (stackGraph F H) q)) ?_
      rcases exists_place F H q with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
      · exact exists_eqToHom_congr (regroupPlace_middle G F H p)
          (exists_eqToHom_trans (exists_eqToHom_symm (vertexColour_inner F H p))
            (exists_eqToHom_trans (vertexColour_outer G F p)
              (vertexColour_inner (stackGraph G F) H _)))
      · exact exists_eqToHom_congr (regroupPlace_outer G F H p)
          (exists_eqToHom_trans (exists_eqToHom_symm (vertexColour_outer F H p))
            (vertexColour_outer (stackGraph G F) H p))
      · exact exists_eqToHom_congr (regroupPlace_secondJunction G F H x)
          (exists_eqToHom_trans (exists_eqToHom_symm (vertexColour_junction F H x))
            (vertexColour_junction (stackGraph G F) H x))
    · exact exists_eqToHom_congr (regroupPlace_firstJunction G F H x)
        (exists_eqToHom_trans
          (exists_eqToHom_symm (vertexColour_junction G (stackGraph F H) x))
          (exists_eqToHom_trans (vertexColour_junction G F x)
            (vertexColour_inner (stackGraph G F) H _)))

end Stack

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- Stacking is associative on classes of graphs. -/
theorem toSpace_stackGraph_assoc :
    toSpace k _ _ _ (stackGraph (stackGraph G F) H) =
      toSpace k _ _ _ (stackGraph G (stackGraph F H)) :=
  (toSpace_eq_of_reindexing k _ _ (Stack.regroup G F H)).symm.trans
    (toSpace_mapRadial _ k isRadiusChange_regroupRadius regroupRadius_eq.1 regroupRadius_eq.2.1)

/-- Stacking is associative on string-net spaces. -/
theorem stackSpace_assoc (a : AnnulusSpace k V W) (b : AnnulusSpace k W X)
    (c : AnnulusSpace k X Y) :
    stackSpace k (stackSpace k a b) c = stackSpace k a (stackSpace k b c) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single G s =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single F r =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [map_add, hf, hg]
      | single H q =>
        rw [← Finsupp.smul_single_one G s, ← Finsupp.smul_single_one F r,
          ← Finsupp.smul_single_one H q, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_smul]
        simp only [map_smul, LinearMap.smul_apply]
        congr 3
        show stackSpace k (stackSpace k (toSpace k _ _ _ G) (toSpace k _ _ _ F))
            (toSpace k _ _ _ H) =
          stackSpace k (toSpace k _ _ _ G) (stackSpace k (toSpace k _ _ _ F) (toSpace k _ _ _ H))
        rw [stackSpace_toSpace, stackSpace_toSpace, stackSpace_toSpace, stackSpace_toSpace]
        exact toSpace_stackGraph_assoc G F H k

end Canon.StringNet
