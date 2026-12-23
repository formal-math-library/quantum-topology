/-
The refinement steps of a triangulated collapsed manifold.
-/
import Canon.Lemmas.StatementNotions.Ptolemy.Refinement.SubdividedDecoration
import Canon.Ptolemy.Proofs.DeterminesExists
import Canon.Ptolemy.Proofs.StrayConePoints
import Canon.Ptolemy.Proofs.Subdivision.Signs

/-!
# Refinements by subdivision

Every finite ordered triangulation of a collapsed manifold refines to its barycentric
subdivision, whose vertex maps are trivial; when they are trivial and a cone point is no vertex,
it refines to a subdivision in which that point is a vertex and no cone point stops being one.

## Main results

* `Ptolemy.refinesTo_subdivision`: subdivisions with centres are refinements.
* `Ptolemy.exists_refinement_vertexMap_one`: trivial vertex maps.
* `Ptolemy.exists_refinement_strayPoints_lt`: fewer stray points.
-/

noncomputable section

open Set Equiv TetrahedralGluing
open scoped Manifold ContDiff

universe u v

namespace Ptolemy

variable {τ : Type v} {g : TetrahedralGluing τ} {Ψ : g.subdivision.space ≃ₜ g.space}
  {Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)}

/-- A subdivision with centres as a flag lift. -/
def flagLiftOfCentres (hΨ : g.HasCentres Ψ Q) : g.FlagLift where
  homeo := Ψ
  lift x := ⟨combinePoint Q x, continuous_combinePoint Q x⟩
  homeo_mk := hΨ.2
  lift_eq_zero := hΨ.combinePoint_eq_zero_iff

/-- A vertex of the subdivision goes to its centre. -/
theorem map_vertex_of_hasCentres (hΨ : g.HasCentres Ψ Q) (x : τ × Perm (Fin 4)) (k : Fin 4) :
    Ψ (g.subdivision.vertex x k) = Quot.mk _ ⟨x.1, Q x k⟩ := by
  refine (hΨ.2 x _).trans (congrArg (fun z => Quot.mk g.Glued ⟨x.1, z⟩) ?_)
  refine stdSimplex.ext (funext fun i => ?_)
  show ∑ j, (Pi.single k 1 : Fin 4 → ℝ) j * Q x j i = Q x k i
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- All old vertices are vertices of the subdivision. -/
theorem idealVertices_subset_image (hΨ : g.HasCentres Ψ Q) :
    g.idealVertices ⊆ Ψ '' g.subdivision.idealVertices := by
  rintro _ ⟨⟨t, a⟩, rfl⟩
  refine ⟨g.subdivision.vertex (t, swap 0 a) 0, ⟨((t, swap 0 a), 0), rfl⟩, ?_⟩
  rw [map_vertex_of_hasCentres hΨ]
  refine congrArg (fun z => Quot.mk g.Glued ⟨t, z⟩) ?_
  refine stdSimplex.ext (funext fun v => ?_)
  have hz : ∀ i, i ≠ 0 → Q (t, swap 0 a) 0 ((swap 0 a) i) = 0 := fun i hi =>
    (hΨ.1 (t, swap 0 a) 0 i).2 (Fin.pos_iff_ne_zero.2 hi)
  obtain ⟨i, rfl⟩ := (swap (0 : Fin 4) a).surjective v
  rcases eq_or_ne i 0 with rfl | hi
  · have hs := stdSimplex.sum_eq_one (Q (t, swap 0 a) 0)
    rw [← Equiv.sum_comp (swap (0 : Fin 4) a), Finset.sum_eq_single 0
      (fun j _ hj => hz j hj) (by simp)] at hs
    refine hs.trans ?_
    show (1 : ℝ) = (Pi.single a 1 : Fin 4 → ℝ) ((swap 0 a) 0)
    simp
  · refine (hz i hi).trans ?_
    show (0 : ℝ) = (Pi.single a 1 : Fin 4 → ℝ) ((swap 0 a) i)
    rw [Pi.single_eq_of_ne fun e => hi ((swap (0 : Fin 4) a).injective
      (e.trans (swap_apply_left _ _).symm))]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {h : g.space ≃ₜ BoundaryCollapse M}

/-- A point of the subdivision off the excluded points goes to one off the excluded points. -/
theorem map_notMem_excludedPoints (hΨ : g.HasCentres Ψ Q)
    (z : ↥(g.subdivision.excludedPoints (Ψ.trans h))ᶜ) : Ψ z.1 ∉ g.excludedPoints h := by
  rintro (hz | hz)
  · obtain ⟨v, hv, e⟩ := idealVertices_subset_image hΨ hz
    exact z.2 (Or.inl (Ψ.injective e ▸ hv))
  · exact z.2 (Or.inr hz)

/-- The map off the excluded points. -/
def excludedLift (hΨ : g.HasCentres Ψ Q) :
    C(↥(g.subdivision.excludedPoints (Ψ.trans h))ᶜ, ↥(g.excludedPoints h)ᶜ) :=
  ⟨fun z => ⟨Ψ z.1, map_notMem_excludedPoints hΨ z⟩,
    (Ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- It commutes with the maps into the manifold. -/
theorem excludedMap_eq_comp (hΨ : g.HasCentres Ψ Q) :
    g.subdivision.excludedMap (Ψ.trans h) = (g.excludedMap h).comp (excludedLift hΨ) :=
  ContinuousMap.ext fun z => by
    have e := congrArg BoundaryCollapse.interiorLift
      ((g.subdivision.mk_excludedMap (Ψ.trans h) z).trans
        (g.mk_excludedMap h (excludedLift hΨ z)).symm)
    rw [BoundaryCollapse.interiorLift_mk (g.subdivision.notMem_boundary_excludedMap (Ψ.trans h) z),
      BoundaryCollapse.interiorLift_mk (g.notMem_boundary_excludedMap h _)] at e
    exact Option.some_inj.1 e

/-- A loop carried by a composite is the carried loop carried by the second map. -/
theorem equivOfPath_map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Z)) (a : C(X, Y)) (b : C(Y, Z)) (e : f = b.comp a) {x : X}
    {z : Z} (γ : Path (f x) z) (γ₁ : Path (b (a x)) z) (hγ : ∀ s, γ s = γ₁ s)
    (p : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f x p) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁
        (FundamentalGroup.map b (a x) (FundamentalGroup.map a x p)) := by
  subst e
  obtain rfl : γ = γ₁ := Path.ext (funext hγ)
  exact congrArg _ (Path.Homotopic.Quotient.map_comp (p := FundamentalGroup.toPath p))

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {x₀ : M} {n : ℕ} {ε : τ → ℤ}

/-- **A subdivision with centres is a refinement.**

Route: the representation of a point is read at the image of a base point of the subdivision
(`Determines.exists_at_base`); the decoration of the subdivision is
`exists_subdividedDecoration`, and the loops off its excluded points map to loops off the old
ones. -/
theorem refinesTo_subdivision [Fintype τ] (hn : 2 ≤ n) (hord : g.IsOrdered)
    (hε : HasCollapseSigns o g h ε) (hΨ : g.HasCentres Ψ Q) :
    RefinesTo (x₀ := x₀) n g h ε g.subdivision (Ψ.trans h)
      fun x => ε x.1 * Perm.sign x.2 := by
  intro c ℓ hc hℓ ρ hρ
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x₀))
  obtain ⟨y, -, -, -, -, -, -, hy, -⟩ :=
    g.subdivision.exists_facePoint_avoid (Ψ.trans h) ((t, 1), 0)
  let z : ↥(g.subdivision.excludedPoints (Ψ.trans h))ᶜ := ⟨_, hy⟩
  let γ : Path (g.subdivision.excludedMap (Ψ.trans h) z) x₀ := PathConnectedSpace.somePath _ _
  let γ₁ : Path (g.excludedMap h (excludedLift hΨ z)) x₀ :=
    γ.cast (ContinuousMap.congr_fun (excludedMap_eq_comp hΨ) z).symm rfl
  obtain ⟨d₁, -, hco₁, hρ₁⟩ := hρ.exists_at_base (excludedLift hΨ z) γ₁
  have := pathConnectedSpace_compl_idealVertices h (excludedLift hΨ z)
  have := pathConnectedSpace_compl_idealVertices (Ψ.trans h) z
  obtain ⟨d', c', ℓ', hc', hℓ', hgen', hco', hrep, heq⟩ :=
    exists_subdividedDecoration (flagLiftOfCentres hΨ) hn hord ε
      (hε.partner_eq_neg hord) (fun x => ε x.1 * Perm.sign x.2) (fun _ => rfl)
      (y₀ := g.subdivision.inclExcluded (Ψ.trans h) z) d₁ hc hco₁ hℓ
  refine ⟨c', ℓ', hc', hℓ', ⟨z, γ, d', hgen', hco', fun p => ?_⟩, heq⟩
  refine (congrArg ρ (equivOfPath_map_comp _ _ _ (excludedMap_eq_comp hΨ) γ γ₁
    (fun _ => rfl) p)).trans ((hρ₁ _).trans ?_)
  refine Eq.trans (congrArg d₁.rep ?_) (hrep _).symm
  exact (Path.Homotopic.Quotient.map_comp (p := FundamentalGroup.toPath p)).symm.trans
    (Path.Homotopic.Quotient.map_comp (f := g.subdivision.inclExcluded (Ψ.trans h))
      (g := (flagLiftOfCentres hΨ).complMap) (p := FundamentalGroup.toPath p))

/-- Every ordered triangulation refines to one with trivial vertex maps. -/
theorem exists_refinement_vertexMap_one [Fintype τ] (hn : 2 ≤ n) (hord : g.IsOrdered)
    (hε : HasCollapseSigns o g h ε) :
    ∃ (τ' : Type v) (_ : Fintype τ') (g' : TetrahedralGluing τ')
      (h' : g'.space ≃ₜ BoundaryCollapse M) (ε' : τ' → ℤ),
      (∀ f, g'.vertexMap f = 1) ∧ HasCollapseSigns o g' h' ε' ∧
        RefinesTo (x₀ := x₀) n g h ε g' h' ε' := by
  obtain ⟨Φ, hΦ⟩ := g.exists_hasCentres_flagCentre
  exact ⟨_, inferInstance, g.subdivision, Φ.trans h, _, fun _ => rfl,
    hasCollapseSigns_subdivision hΦ hε, refinesTo_subdivision hn hord hε hΦ⟩

/-- Every set of labels begins some order. -/
theorem exists_perm_beginning : ∀ P : Finset (Fin 4), P.Nonempty →
    ∃ π : Perm (Fin 4), ∃ k : Fin 4, ∀ i, π i ∈ P ↔ i ≤ k := by
  decide

/-- A triangulation with trivial vertex maps and a stray point refines to one with fewer. -/
theorem exists_refinement_strayPoints_lt [Fintype τ] (hn : 2 ≤ n)
    (hv : ∀ f, g.vertexMap f = 1) (hε : HasCollapseSigns o g h ε)
    (hne : (strayPoints g h).Nonempty) :
    ∃ (τ' : Type v) (_ : Fintype τ') (g' : TetrahedralGluing τ')
      (h' : g'.space ≃ₜ BoundaryCollapse M) (ε' : τ' → ℤ),
      (∀ f, g'.vertexMap f = 1) ∧ HasCollapseSigns o g' h' ε' ∧
        RefinesTo (x₀ := x₀) n g h ε g' h' ε' ∧
        (strayPoints g' h').ncard < (strayPoints g h).ncard := by
  classical
  obtain ⟨z, hz⟩ := hne
  obtain ⟨⟨t, c⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨π, k, hk⟩ := exists_perm_beginning (positiveLabels c) (positiveLabels_nonempty c)
  set a := flagCentre (t, π) k
  have hval : ∀ i, a (π i) = if i ≤ k then 1 / ((k : ℝ) + 1) else 0 := fun i => by
    rw [flagCentre_apply (t, π) k i]
    fin_cases k <;> fin_cases i <;>
      simp [Canon.BarycentricChamber.ofCentred] <;> norm_num
  have hmem : ∀ v, a v = 0 ↔ v ∉ positiveLabels c := fun v => by
    obtain ⟨i, rfl⟩ := π.surjective v
    rw [hval, hk]
    split_ifs with hi <;> simp [hi]
    positivity
  have hsupp : SameSupport a c := fun v => by simp [hmem, positiveLabels]
  have hequal : ∀ i j, a i ≠ 0 → a j ≠ 0 → a i = a j := fun i j hi hj => by
    obtain ⟨i, rfl⟩ := π.surjective i
    obtain ⟨j, rfl⟩ := π.surjective j
    rw [hval] at hi hj ⊢
    rw [hval, if_pos (by by_contra e; simp [e] at hi), if_pos (by by_contra e; simp [e] at hj)]
  have hS := isStarClosed_setOf_mk_eq hv (Quot.mk g.Glued ⟨t, c⟩) hsupp
  obtain ⟨Φ, hΦ⟩ := g.exists_hasCentres_flagCentre
  set Φ' := Φ.trans (cellMoveHomeo hv hsupp hS)
  have hΦ' := hΦ.trans_cellMoveHomeo hv hsupp hS hequal
  have hord : g.IsOrdered := fun f b d _ _ hbd => by rw [hv f]; exact hbd
  refine ⟨_, inferInstance, g.subdivision, Φ'.trans h, _, fun _ => rfl,
    hasCollapseSigns_subdivision hΦ' hε, refinesTo_subdivision hn hord hε hΦ', ?_⟩
  have hvert : Φ' (g.subdivision.vertex (t, π) k) = Quot.mk g.Glued ⟨t, c⟩ := by
    rw [map_vertex_of_hasCentres hΦ']
    refine congrArg (fun w => Quot.mk g.Glued ⟨t, w⟩) ?_
    show movePoint _ a c t a = c
    rw [movePoint, if_pos (show t ∈ {t' | Quot.mk g.Glued ⟨t', c⟩ = Quot.mk g.Glued ⟨t, c⟩}
      from rfl), moveTo_self]
  refine lt_of_le_of_lt ?_ (ncard_sdiff_singleton_lt_of_mem hz (finite_strayPoints g h))
  rw [← ncard_image_of_injective _ Φ'.injective]
  refine ncard_le_ncard ?_ ((finite_strayPoints g h).subset sdiff_subset)
  rintro _ ⟨p, ⟨hp, hpV⟩, rfl⟩
  refine ⟨⟨hp, fun hV => ?_⟩, fun he => ?_⟩
  · obtain ⟨w, hw, e⟩ := idealVertices_subset_image hΦ' hV
    exact hpV (Φ'.injective e ▸ hw)
  · rw [mem_singleton_iff, ← hvert] at he
    exact hpV (Φ'.injective he ▸ ⟨((t, π), k), rfl⟩)

end Ptolemy

end
