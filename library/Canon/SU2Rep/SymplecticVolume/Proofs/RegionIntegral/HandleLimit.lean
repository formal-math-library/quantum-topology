/-
The limit of the weighted integral of a cut with one face and no sides.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Coordinates
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Cut
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.PolygonGroup
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.WeightedMass

/-!
# The weighted integral of a face of handles

A cut with one face and no sides has `g` handles, and by Hopficity their values are standard
generators of the group.  An admissible function of its letters is then a class function of the
tuple of the handles, so the weighted averages tend to its integral against the Liouville measure.

## Main statements

* `ConjectureProofs.SymplecticVolume.isStandardGenerators_of_surjective`: generators satisfying
  the relation are standard.
* `ConjectureProofs.SymplecticVolume.tendsto_integral_faceVal_of_sides_eq_nil`: the limit.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SU2Rep

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {α κ : Type*} {c u : κ → α}
  {val : α → Γ} {V : Face α κ}

/-- **Generators of a surface group which satisfy its relation are standard**, as the group is
Hopfian. -/
theorem isStandardGenerators_of_surjective (hab : IsStandardGenerators a b) {a' b' : Fin g → Γ}
    (hrel : commutatorProd a' b' g = 1)
    (hgen : Subgroup.closure (Set.range (Sum.elim a' b')) = ⊤) : IsStandardGenerators a' b' := by
  obtain ⟨ψ, hψ⟩ := hab.exists_hom (Sum.elim a' b') (by
    rw [map_commutatorProd]
    simpa using hrel)
  have hψk : ∀ k, ψ (Sum.elim a b k) = Sum.elim a' b' k := fun k => by
    simpa using hψ (FreeGroup.of k)
  have hsurj : Function.Surjective ψ := MonoidHom.range_eq_top.1 <| top_le_iff.1 <|
    hgen ▸ (Subgroup.closure_le _).2 (by
      rintro _ ⟨k, rfl⟩
      exact ⟨_, hψk k⟩)
  obtain ⟨θ⟩ := nonempty_mulEquiv_orientableWord hab
  have hinj : Function.Injective ψ := (Function.Injective.of_comp_iff' ψ θ.bijective).1
    (injective_of_surjective_orientableWord hab (f := ψ.comp θ.toMonoidHom)
      (hsurj.comp θ.surjective))
  convert hab.map_mulEquiv (MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩) using 1
  exacts [funext fun j => (hψk (Sum.inl j)).symm, funext fun j => (hψk (Sum.inr j)).symm]

/-- The letters of the handles of a face, as a family of pairs. -/
def Face.handleLetter (V : Face α κ) (p : Fin V.handles.length × Fin 2) : α :=
  ![(V.handles[p.1]).1, (V.handles[p.1]).2] p.2

/-- The family takes the letters of the handles as values. -/
theorem Face.mem_handleLetters_iff (V : Face α κ) {x : α} :
    x ∈ V.handleLetters ↔ ∃ p, V.handleLetter p = x := by
  simp only [Face.handleLetters, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rcases hx with rfl | rfl
    exacts [⟨(⟨i, hi⟩, 0), rfl⟩, ⟨(⟨i, hi⟩, 1), rfl⟩]
  · rintro ⟨⟨i, s⟩, rfl⟩
    refine ⟨V.handles[i], List.getElem_mem _, ?_⟩
    fin_cases s <;> simp [Face.handleLetter]

/-- With distinct letters the family is one-to-one. -/
theorem Face.injective_handleLetter (V : Face α κ) (hnd : V.handleLetters.Nodup) :
    Function.Injective V.handleLetter := by
  obtain ⟨hne, hpw⟩ := List.nodup_flatMap.1 hnd
  rw [List.pairwise_iff_getElem] at hpw
  have hdisj : ∀ i j, (i : Fin V.handles.length) < j → ∀ s t,
      V.handleLetter (i, s) ≠ V.handleLetter (j, t) := by
    intro i j hij s t he
    refine hpw i j i.2 j.2 hij (a := V.handleLetter (i, s)) ?_ ?_
    · fin_cases s <;> simp [Face.handleLetter]
    · rw [he]
      fin_cases t <;> simp [Face.handleLetter]
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd he (hdisj i j hij s t)
  · have hd : (V.handles[i]).1 ≠ (V.handles[i]).2 := by simpa using hne _ (List.getElem_mem i.2)
    fin_cases s <;> fin_cases t
    exacts [rfl, absurd he hd, absurd he.symm hd, rfl]
  · exact absurd he.symm (hdisj j i hij t s)

/-- A face without sides has the value of the relator at its family. -/
theorem faceVal_eq_relator {M : Type*} [Group M] (hV : V.sides = []) (x : α → M) :
    faceVal c u x V = relator (x ∘ V.handleLetter) V.handles.length := by
  have h : V.handles.map (handleVal x) = List.ofFn (handle (x ∘ V.handleLetter)) := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    simp [handle, handleVal, Face.handleLetter]
  rw [faceVal, hV, sidesVal_nil, mul_one, handlesVal, h, relator,
    List.take_of_length_le (by simp)]

variable [Fintype α] [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
  (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- **The averages of an admissible function on a face of handles**, weighted by a central
approximate unit at its relation, tend to its integral against the Liouville measure. -/
theorem tendsto_integral_faceVal_of_sides_eq_nil (hab : IsStandardGenerators a b) (hg : 2 ≤ g)
    (hcut : IsCut c u val g [V]) (hV : V.sides = [])
    {χ : ℕ → specialUnitaryGroup (Fin 2) ℂ → ℝ}
    (hχ : IsApproxUnit atTop μ χ) (hcen : ∀ n k z, χ n (k * z * k⁻¹) = χ n z)
    (G : C(α → specialUnitaryGroup (Fin 2) ℂ, ℝ)) (hG : IsAdmissible c u [V] G)
    (F : C(RepSpace Γ, ℝ))
    (hF : ∀ ρ, F (RepSpace.mk ρ) = G fun a => ρ (val a)) :
    Tendsto (fun n => ∫ x, χ n (faceVal c u x V) * G x ∂Measure.pi fun _ : α => μ) atTop
      (𝓝 (volumeFactor g * ∫ p, F p ∂liouvilleMeasure g Γ)) := by
  classical
  have hends : V.ends = [] := by simp [Face.ends, hV]
  obtain rfl : V.handles.length = g := by
    have h := hcut.count
    simp [hends, Face.handleLetters, List.length_flatMap] at h
    omega
  set h := V.handleLetter
  have hinj : Function.Injective h :=
    V.injective_handleLetter (by simpa using hcut.wellFormed.nodup_handles)
  have hletter : ∀ {x}, Letter c u [V] x → ∃ p, h p = x := fun ha => by
    rcases ha with ha | ⟨e, b, he, -⟩
    · exact V.mem_handleLetters_iff.1 (by simpa using ha)
    · simp [hends] at he
  have hab' : IsStandardGenerators (fun i => val (h (i, 0))) fun i => val (h (i, 1)) := by
    refine isStandardGenerators_of_surjective hab ?_ (top_le_iff.1 ?_)
    · exact (faceVal_eq_relator (c := c) (u := u) hV val).symm.trans
        (hcut.faceVal_eq_one V (by simp))
    · rw [← hcut.closure_eq_top, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨i, s⟩, rfl⟩ := hletter hx
      fin_cases s
      exacts [Subgroup.subset_closure ⟨Sum.inl i, rfl⟩,
        Subgroup.subset_closure ⟨Sum.inr i, rfl⟩]
  -- the class function of the tuple of the handles
  let G' : (Fin V.handles.length × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) → ℝ :=
    fun y => G (Function.extend h y 1)
  have hGh : ∀ x, G x = G' (x ∘ h) := fun x => hG.congr _ _ fun a ha => by
    obtain ⟨p, rfl⟩ := hletter ha
    exact (hinj.extend_apply (x ∘ h) 1 p).symm
  have hconj : ∀ k y, G' (fun p => k * y p * k⁻¹) = G' y := fun k y => by
    refine Eq.trans ?_ (hG.gauge V (by simp) k (Function.extend h y 1))
    refine hG.congr _ _ fun a ha => ?_
    obtain ⟨p, rfl⟩ := hletter ha
    have hm : h p ∈ V.handleLetters := V.mem_handleLetters_iff.2 ⟨p, rfl⟩
    simp [gauge, gaugeLeft, gaugeRight, LeftLetter, RightLetter, hm, hinj.extend_apply]
  have hG'c : Continuous G' := G.continuous.comp <| continuous_pi fun a => by
    by_cases ha : ∃ p, h p = a
    · obtain ⟨p, rfl⟩ := ha
      simpa [hinj.extend_apply] using continuous_apply p
    · simpa [Function.extend_apply' _ _ _ ha] using continuous_const
  let F' : C(ConjOrbits (Fin V.handles.length × Fin 2) (specialUnitaryGroup (Fin 2) ℂ), ℝ) :=
    ⟨Quotient.lift G' fun y z hyz => by
      obtain ⟨k, rfl⟩ := hyz
      exact (hconj k y).symm, continuous_quot_lift _ hG'c⟩
  have hFF : ∀ p, F' (toOrbit (fun i => val (h (i, 0))) (fun i => val (h (i, 1))) p) = F p := by
    intro p
    induction p using Quotient.inductionOn with | _ ρ => ?_
    refine Eq.trans ?_ ((hF ρ).trans (hGh _)).symm
    refine congrArg G' (funext fun q => ?_)
    obtain ⟨i, s⟩ := q
    fin_cases s <;> rfl
  have hmain := tendsto_integral_orbitLaw μ hab' hg hχ hcen F'
  simp only [hFF] at hmain
  refine hmain.congr fun n => ?_
  have hmp := measurePreserving_comp_injective μ hinj
  rw [← hmp.map_eq, integral_map
    (f := fun y => χ n (relator y V.handles.length) * F' (conjOrbit y))
    hmp.measurable.aemeasurable
    (((hχ.continuous n).comp (continuous_relator _)).mul
      (F'.continuous.comp continuous_conjOrbit)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [faceVal_eq_relator hV, hGh]
  rfl

end ConjectureProofs.SymplecticVolume

end
