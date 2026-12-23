/-
Tests of the charts of the rank two cusps of a complete hyperbolic 3-manifold.
-/
import Canon.Published3.Hyperbolic.CuspChart
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Lemmas.Links3.Hyperbolic.CuspChart

/-!
# Charts of rank two cusps, tested

* A chart is a closed embedding, and the images of the charts are the cusp neighbourhoods of
  `Hyperbolic.CompleteStructure.IsCuspNeighbourhood`.
* The circles of the torus at height one are closed geodesics of the boundary torus of the cusp, of
  the lengths `|w₁|` and `|w₂|`.
* The quotient of `H³` by a lattice of translations has a chart on each horoball about `∞`, and the
  quotient by a cyclic group has no chart.
* The second of the two generators may be changed by the first.
-/

namespace Published3.TorusCuspChartSanity

open Hyperbolic Set

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {w₁ w₂ : ℂ}
  {e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X}

/-- A chart embeds the product of a torus and a ray as a closed subset. -/
theorem isClosedEmbedding (h : IsTorusCuspChart S w₁ w₂ e) : Topology.IsClosedEmbedding e :=
  h.isClosedEmbedding

/-- The cusp neighbourhoods are the images of the charts. -/
theorem isCuspNeighbourhood_iff (C : Set X) : S.IsCuspNeighbourhood C ↔
    ∃ (w₁ w₂ : ℂ) (e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X),
      IsTorusCuspChart S w₁ w₂ e ∧ range e = C := by
  constructor
  · rintro ⟨g, ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩, rfl⟩
    obtain ⟨e, he, hrange, -⟩ := exists_isTorusCuspChart hinv h₁ h₂ hli hstab
    exact ⟨w₁, w₂, e, he, hrange⟩
  · rintro ⟨w₁, w₂, e, he, rfl⟩
    exact he.isCuspNeighbourhood

/-- The point `e^{2πis}` of the circle is the class of `s` in `ℝ / ℤ`. -/
private theorem symm_exp (s : ℝ) : (AddCircle.homeomorphCircle one_ne_zero).symm
    (Circle.exp (2 * Real.pi * s)) = (s : UnitAddCircle) := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_one]

/-- The circles of the first factor, at height one, are closed geodesics of length `|w₁|` of the
boundary torus of the cusp. -/
theorem isCurveLength_fst (h : IsTorusCuspChart S w₁ w₂ e) (y : UnitAddCircle) :
    S.IsCurveLength (range e) id (fun u =>
      e ((AddCircle.homeomorphCircle one_ne_zero).symm u, y, ⟨1, self_mem_Ici⟩)) ‖w₁‖ := by
  obtain ⟨y⟩ := y
  obtain ⟨g, γ₁, γ₂, hg, hrange, h₁, -, hstab, hexp⟩ := h.exists_isCuspHoroball
  rw [hrange]
  refine CompleteStructure.isCurveLength_of_translation S hg
    ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert _ _))).1 h₁ (h.linearIndependent.ne_zero 0)
    (y * w₂) _ fun s => ?_
  rw [symm_exp]
  exact (hexp s y _).trans (congrArg (fun z => S.proj (g • UpperHalfSpace.mk z _ _)) (add_comm _ _))

/-- The circles of the second factor, at height one, are closed geodesics of length `|w₂|` of the
boundary torus of the cusp. -/
theorem isCurveLength_snd (h : IsTorusCuspChart S w₁ w₂ e) (x : UnitAddCircle) :
    S.IsCurveLength (range e) id (fun u =>
      e (x, (AddCircle.homeomorphCircle one_ne_zero).symm u, ⟨1, self_mem_Ici⟩)) ‖w₂‖ := by
  obtain ⟨x⟩ := x
  obtain ⟨g, γ₁, γ₂, hg, hrange, -, h₂, hstab, hexp⟩ := h.exists_isCuspHoroball
  rw [hrange]
  refine CompleteStructure.isCurveLength_of_translation S hg
    ((hstab γ₂).2 (Subgroup.subset_closure (mem_insert_of_mem _ rfl))).1 h₂
    (h.linearIndependent.ne_zero 1) (x * w₁) _ fun s => ?_
  rw [symm_exp]
  exact hexp x s _

/-- In the quotient of `H³` by the translations by `m w₁ + n w₂` the horoball above the height `a`
has the chart that sends `(x, y, t)` to the image of `(x w₁ + y w₂, a t)`.  Its translation vectors
are `w₁ / a` and `w₂ / a`. -/
theorem exists_isTorusCuspChart_cuspModel (h : LinearIndependent ℝ ![w₁, w₂]) {a : ℝ} (ha : 0 < a) :
    ∃ e, IsTorusCuspChart (cuspModel w₁ w₂ h) (w₁ / a) (w₂ / a) e ∧
      ∀ (x y : ℝ) (t : Ici (1 : ℝ)), e (x, y, t) = (cuspModel w₁ w₂ h).proj
        (UpperHalfSpace.mk (x * w₁ + y * w₂) (a * t)
          (mul_pos ha (lt_of_lt_of_le one_pos t.2))) := by
  have himg : ∀ γ ∈ (cuspModel w₁ w₂ h).Γ,
      γ '' closedHoroball (dilationMatrix a ha) = closedHoroball (dilationMatrix a ha) := by
    intro γ hγ
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    rw [show closedHoroball (dilationMatrix a ha) = {p | a ≤ p.t} from
      image_dilationMatrix_smul a ha]
    exact image_setOf_le_t_of_forall_t_eq _ (fun p => translation_apply_t _ p) a
  obtain ⟨e, he, -, hexp⟩ := exists_isTorusCuspChart (fun γ hγ => Or.inl (himg γ hγ))
    (fun p => translation_dilationMatrix_smul a ha w₁ p)
    (fun p => translation_dilationMatrix_smul a ha w₂ p) (linearIndependent_pair_div h ha.ne')
    fun γ => ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, himg γ hγ⟩⟩
  refine ⟨e, he, fun x y t => (hexp x y t).trans (congrArg _ (UpperHalfSpace.ext ?_ ?_))⟩
  · have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    rw [dilationMatrix_smul_z, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z]
    field_simp
  · rw [dilationMatrix_smul_t, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t]

/-- A quotient of `H³` by a cyclic group, for example by a group of translations with one generator,
has no chart of a rank two cusp. -/
theorem not_isTorusCuspChart_of_le_zpowers {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hS : S.Γ ≤ Subgroup.zpowers γ) : ¬ IsTorusCuspChart S w₁ w₂ e := fun h =>
  CuspSanity.not_isCuspNeighbourhood_of_le_zpowers S γ hS _ h.isCuspNeighbourhood

/-- The translations by `w₁` and `w₁ + w₂` generate the same group as those by `w₁` and `w₂`, and
they have a chart with the same image. -/
theorem isTorusCuspChart_add (h : IsTorusCuspChart S w₁ w₂ e) :
    IsTorusCuspChart S w₁ (w₁ + w₂) fun p => e (p.1 + p.2.1, p.2.1, p.2.2) := by
  obtain ⟨hinj, g, hg⟩ := h
  refine ⟨fun p q hpq => ?_, g, fun x y t => ?_⟩
  · have h := hinj hpq
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, add_left_inj] at h1
    exact Prod.ext h1 (Prod.ext h2 h3)
  · refine (hg (x + y) y t).trans (congrArg (fun z => S.proj (g • UpperHalfSpace.mk z _ _)) ?_)
    push_cast
    ring

end Published3.TorusCuspChartSanity
