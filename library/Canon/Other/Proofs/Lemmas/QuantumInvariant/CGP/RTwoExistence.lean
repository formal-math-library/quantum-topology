import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Generators
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo

/-!
# The invariant at `r = 2` of a closed manifold with a non-zero class has a value

A non-zero class of a connected manifold is non-zero on some closed curve. So in a surgery
presentation some degree is non-zero in `ℂ / 2ℤ`, and the new cores are moved until none is. Every
reduced Kirby colour of a non-zero degree is then projective, so the presentation has a value.

## Main results

* `Canon.UnrolledWeightModule.projective_highestWeightModule_two`
* `Canon.ColouredTriple.exists_presents_ofClosed`
* `Canon.ColouredTriple.exists_isRenormalizedTwo_ofClosed`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule

/-- At `r = 2` the module `V (a + 1)` is projective unless `a` is an even integer. -/
theorem UnrolledWeightModule.projective_highestWeightModule_two {a : ℂ}
    (ha : (QuotientAddGroup.mk a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0) :
    Projective (highestWeightModule 2 (a + 1)) := by
  by_cases h : ∃ n : ℤ, a + 1 = n
  · obtain ⟨n, hn⟩ := h
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show a + 1 = (k : ℂ) * (2 : ℕ) by rw [hn]; push_cast; ring]
      exact projective_highestWeightModule_of_mul k
    · refine absurd ((QuotientAddGroup.eq_zero_iff _).2 ?_) ha
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by push_cast at hn; simp; linear_combination -hn⟩
  · exact projective_highestWeightModule fun n hn => h ⟨n, hn⟩

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] (N : ClosedOrientedManifold 3)
  (c : singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

private lemma ofClosed_strand_elim {p : Prop} (e : (ofClosed (r := r) N c).graph.Strand) : p := by
  rcases e with e | e <;> exact e.elim0

/-- The triple of a manifold, no graph and a class is compatible. -/
theorem isCompatible_ofClosed : (ofClosed (r := r) N c).IsCompatible :=
  fun e => ofClosed_strand_elim N c e

private lemma ofClosed_image : (ofClosed (r := r) N c).graph.image = ∅ :=
  eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e, -⟩ | ⟨k, -⟩
    · exact ofClosed_strand_elim N c e
    · exact k.elim0

/-- A non-zero class of a connected manifold is non-zero on a loop off the empty graph. -/
private lemma exists_loop_omega_ne_zero [ConnectedSpace N.carrier] (hc : c ≠ 0) :
    ∃ γ : C(Circle, ↥(ofClosed (r := r) N c).graph.imageᶜ),
      (ofClosed (r := r) N c).omega (loopHomologyClass γ) ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, N.carrier), c (loopHomologyClass γ) ≠ 0 := by
    by_contra! h
    obtain ⟨x⟩ := (PathConnectedSpace.nonempty : Nonempty N.carrier)
    refine hc (AddMonoidHom.ext fun z => ?_)
    obtain ⟨b, rfl⟩ : ∃ b, hurewiczHom x b = z := by
      rw [hurewiczHom_eq_toHomology]
      exact (Hurewicz.hurewiczIso x).toLinearEquiv.surjective z
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective b.toMul
    obtain rfl : Additive.ofMul (Abelianization.of q) = b := congrArg Additive.ofMul hq
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    have e : ∀ {y : N.carrier} (hy : p.circleCurve 1 = y),
        hurewiczHom y (abelianizedClass (FundamentalGroup.fromPath
          (.mk (((circlePath.map p.circleCurve.continuous).cast hy.symm hy.symm))))) =
          loopHomologyClass p.circleCurve := by
      intro y hy
      subst hy
      rfl
    have hp : (circlePath.map p.circleCurve.continuous).cast p.circleCurve_one.symm
        p.circleCurve_one.symm = p := Path.ext (funext fun t => p.circleCurve_exp t)
    have := h p.circleCurve
    rw [← e p.circleCurve_one, hp] at this
    exact this
  refine ⟨⟨fun w => ⟨γ w, fun h => (ofClosed_image (r := r) N c ▸ h :)⟩,
    γ.continuous.subtype_mk _⟩, ?_⟩
  exact ne_of_eq_of_ne (congrArg c (singularHomologyMap_loopHomologyClass _ _)) hγ

/-- A connected closed manifold with a non-zero class is presented by a non-empty link on which
no induced degree is zero. -/
theorem exists_presents_ofClosed [ConnectedSpace N.carrier] (hc : c ≠ 0) :
    ∃ (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (L : SpatialFramedLink),
      D.Presents (ofClosed N c) g L ∧ D.numSurgery ≠ 0 ∧ ∀ j, g j ≠ 0 := by
  obtain ⟨L, τ, ψ, σ, G, g, hτ, hg, hR⟩ :=
    (ofClosed (r := r) N c).exists_surgery_isReadBy ‹ConnectedSpace N.carrier›
  obtain ⟨γ, hγ⟩ := exists_loop_omega_ne_zero (r := r) N c hc
  rcases hR.exists_degree_notMem_or_meridian (H := ⊥) (isCompatible_ofClosed N c) hg
      (fun h => hγ (AddSubgroup.mem_bot.1 h)) with ⟨a, ha⟩ | ⟨e, -⟩
  · obtain ⟨L', τ', ψ', σ', G', g', hn, hτ', hg', hR', hI⟩ :=
      hR.exists_isReadBy_of_degree hg hτ ha
    obtain ⟨D, num, h⟩ := SurgeryRibbonDiagram.exists_presents_of_isReadBy hτ' hg' hR'
    exact ⟨D, _, L', h, Fin.equiv_iff_eq.1 ⟨num⟩ ▸ hn ▸ a.pos.ne',
      fun j hj => hI (num.symm j) (AddSubgroup.mem_bot.2 hj)⟩
  · exact ofClosed_strand_elim N c e

/-- A connected closed manifold with a non-zero class has a value of the invariant `Z₂`. -/
theorem exists_isRenormalizedTwo_ofClosed [ConnectedSpace N.carrier] (hc : c ≠ 0) :
    ∃ (D : SurgeryRibbonDiagram 2) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (L : SpatialFramedLink) (z : ℂ), (ofClosed N c).IsRenormalizedTwo D g L z := by
  obtain ⟨D, g, L, hP, hn, hg⟩ := exists_presents_ofClosed (r := 2) N c hc
  choose a ha using fun j => QuotientAddGroup.mk_surjective (g j)
  obtain ⟨x, hx⟩ : ∃ x, IsProjectiveRenormalizedValue 2
      (D.colour fun j => highestWeightModule 2 (a j + 1)) x := by
    refine exists_isProjectiveRenormalizedValue _ ?_
    obtain ⟨num, T, τ, ψ, σ, hdep, -⟩ := hP
    let i : Fin D.numSurgery := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact hdep.hasEdgeColouredIn_colour _ (k := .inl (num.symm i))
      (by simpa using projective_highestWeightModule_two (ha i ▸ hg i))
  exact ⟨D, g, L, _, isCompatible_ofClosed N c, hP, .inl ⟨hn, hg⟩, a, x, ha, hx, rfl⟩

end ColouredTriple

end Canon

end
