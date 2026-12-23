import Canon.Braid.Homological.HalfTwist.Proofs
import Canon.Lemmas.Braid.Homological.Transfer
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso

/-!
# Artin generators and their matrices for any punctures of the unit disc

A homeomorphism of the unit disc that fixes the circle and carries one set of punctures onto
another gives an isomorphism of the braid groups, by conjugation, and an isomorphism of the
homology modules of the covers over the Laurent polynomials that intertwines the two
representations.  So for any `n` punctures the conjugates of the half twists are images of the
Artin generators under an isomorphism with Artin's braid group, and they act by the
Lawrence–Krammer matrices.

## Main results

* `StandardForms.LawrenceKrammer.exists_conjEquiv`: the isomorphism of braid groups.
* `StandardForms.LawrenceKrammer.exists_linearEquiv_of_isPunctureMap`: the intertwiner.
* `StandardForms.LawrenceKrammer.free_rank_coverHomology`: freeness and rank.
* `StandardForms.LawrenceKrammer.exists_artinIso_basis`: generators and matrices.
-/

open Metric Set CategoryTheory TensorProduct

namespace StandardForms.LawrenceKrammer

variable {P Q : Finset (ball (0 : ℂ) 1)} {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- Conjugation by a boundary-fixing homeomorphism that carries `P` onto `Q` is an isomorphism
of the braid groups of the two punctured discs. -/
theorem exists_conjEquiv (hφ : Braid.IsPunctureMap P Q φ) :
    ∃ c : Braid.DiscBraidGroup P ≃* Braid.DiscBraidGroup Q, ∀ h : Braid.discHomeoGroup P,
      c (QuotientGroup.mk h) = QuotientGroup.mk ⟨φ * h.1 * φ⁻¹, hφ.conj_mem h.2⟩ := by
  let e : Braid.discHomeoGroup P ≃* Braid.discHomeoGroup Q :=
    { toFun := fun h => ⟨φ * h.1 * φ⁻¹, hφ.conj_mem h.2⟩
      invFun := fun h => ⟨φ.symm * h.1 * φ.symm⁻¹, hφ.symm.conj_mem h.2⟩
      left_inv := fun h => Subtype.ext (by ext z; simp)
      right_inv := fun h => Subtype.ext (by ext z; simp)
      map_mul' := fun h k => Subtype.ext (by ext z; simp) }
  refine ⟨QuotientGroup.congr (Homeomorph.isotopicToOne (Braid.discHomeoGroup P))
    (Homeomorph.isotopicToOne (Braid.discHomeoGroup Q)) e ?_, fun h => rfl⟩
  refine le_antisymm ?_ fun h hh => ?_
  · rintro _ ⟨h, hh, rfl⟩
    have h' := hφ.isotopicThrough_conj (Homeomorph.mem_isotopicToOne.1 hh)
    rw [mul_one, mul_inv_cancel] at h'
    exact Homeomorph.mem_isotopicToOne.2 h'
  · refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    have h' := hφ.symm.isotopicThrough_conj (Homeomorph.mem_isotopicToOne.1 hh)
    rw [mul_one, mul_inv_cancel] at h'
    exact Homeomorph.mem_isotopicToOne.2 h'

/-- A boundary-fixing homeomorphism that carries `P` onto `Q` gives an isomorphism of the
homology modules over the Laurent polynomials, which carries the action of a braid to that of
its conjugate. -/
theorem exists_linearEquiv_of_isPunctureMap (hφ : Braid.IsPunctureMap P Q φ) (k : ℕ) :
    ∃ E : Braid.coverHomology P k ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
        Braid.coverHomology Q k,
      ∀ (h : Braid.discHomeoGroup P) v,
        E ((Braid.coverHomologyRep P k (QuotientGroup.mk h)).val v) =
          (Braid.coverHomologyRep Q k
            (QuotientGroup.mk ⟨φ * h.1 * φ⁻¹, hφ.conj_mem h.2⟩)).val (E v) := by
  obtain ⟨Ψ, hproj, hdeck, hbase⟩ := hφ.exists_coverEquiv
  let 𝓕 := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)
  let E : Braid.coverHomology P k ≃+ Braid.coverHomology Q k :=
    (𝓕.mapIso (TopCat.isoOfHomeo Ψ)).toLinearEquiv.toAddEquiv
  have hmap : ∀ (f : C(Braid.LKCover P, Braid.LKCover P))
      (f' : C(Braid.LKCover Q, Braid.LKCover Q)),
      (∀ x, Ψ (f x) = f' (Ψ x)) → ∀ v : Braid.coverHomology P k,
        E (Braid.coverHomologyMap P ℤ k f v) = Braid.coverHomologyMap Q ℤ k f' (E v) := by
    intro f f' hf v
    have h : TopCat.ofHom f ≫ (TopCat.isoOfHomeo Ψ).hom =
        (TopCat.isoOfHomeo Ψ).hom ≫ TopCat.ofHom f' := TopCat.ext hf
    have h' := congrArg 𝓕.map h
    rw [𝓕.map_comp, 𝓕.map_comp] at h'
    exact congrArg (fun φ => φ.hom v) h'
  have hof : ∀ (R : Finset (ball (0 : ℂ) 1)) (g : Multiplicative (ℤ × ℤ))
      (v : Braid.coverHomology R k), MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v =
        Braid.coverHomologyMap R ℤ k
          (Braid.LKCover.deck R g : Braid.LKCover R ≃ₜ Braid.LKCover R) v := by
    intro R g v
    show (Braid.deckRep R ℤ k).asAlgebraHom (MonoidAlgebra.of ℤ _ g) v = _
    rw [Representation.asAlgebraHom_of]
    rfl
  have hsmul : ∀ (a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (v : Braid.coverHomology P k),
      E (a • v) = a • E v := by
    intro a v
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [hof, hof]
      exact hmap _ _ (hdeck g) v
    | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
    | smul n a ha => rw [smul_assoc, smul_assoc, map_zsmul, ha]
  refine ⟨{ E with map_smul' := hsmul }, fun h v => hmap _ _ (fun x => ?_) v⟩
  exact hφ.coverEquiv_lift hproj hdeck hbase h ⟨φ * h.1 * φ⁻¹, hφ.conj_mem h.2⟩
    (fun z => by simp) x

/-- For any `n ≥ 1` punctures of the unit disc the second homology of the cover is free of rank
`n (n - 1) / 2` over the Laurent polynomials. -/
theorem free_rank_coverHomology {n : ℕ} (hn : 0 < n) (hP : P.card = n) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (Braid.coverHomology P 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (Braid.coverHomology P 2) =
        (n.choose 2 : Cardinal) := by
  obtain ⟨φ, hφ⟩ := Braid.exists_isPunctureMap (P := Braid.standardPunctures n) (Q := P)
    (by rw [Braid.standardPunctures_card, hP])
  obtain ⟨E, -⟩ := exists_linearEquiv_of_isPunctureMap hφ 2
  obtain ⟨hfree, hrank, -⟩ := Braid.coverHomologyRep_halfTwist_proved n hn
  exact ⟨Module.Free.of_equiv E, by rw [← E.rank_eq, hrank]⟩

/-- **Artin generators and matrices for any punctures.**  A boundary-fixing homeomorphism that
carries the `n` standard punctures onto `P` gives an isomorphism of Artin's braid group with
that of the punctured disc sending `σ i` to the conjugate of the half twist, and a basis over
the field of fractions in which these act by `LawrenceKrammer.genMatrix q t n i`. -/
theorem exists_artinIso_basis {n : ℕ} (hn : 0 < n)
    (hφ : Braid.IsPunctureMap (Braid.standardPunctures n) P φ) :
    ∃ f : Braid.BraidGroup n ≃* Braid.DiscBraidGroup P,
      (∀ i, f (Braid.BraidGroup.σ i) = QuotientGroup.mk
        ⟨φ * (Braid.halfTwist n i).1 * φ⁻¹, hφ.conj_mem (Braid.halfTwist n i).2⟩) ∧
      ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2}
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
            ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] Braid.coverHomology P 2),
        ∀ i : Fin (n - 1),
          LinearMap.toMatrix v v
              (LinearMap.baseChange (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (Braid.coverHomologyRep P 2 (f (Braid.BraidGroup.σ i))).val) =
            _root_.LawrenceKrammer.genMatrix
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
              (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
              n i := by
  obtain ⟨c, hc⟩ := exists_conjEquiv hφ
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_isPunctureMap hφ 2
  obtain ⟨f₀, hf₀, hσ⟩ := Braid.exists_braidGroup_hom_bijective n
  obtain ⟨-, -, v, hv⟩ := Braid.coverHomologyRep_halfTwist_proved n hn
  have hf : ∀ i, ((MulEquiv.ofBijective f₀ hf₀).trans c) (Braid.BraidGroup.σ i) =
      QuotientGroup.mk ⟨φ * (Braid.halfTwist n i).1 * φ⁻¹, hφ.conj_mem (Braid.halfTwist n i).2⟩ :=
    fun i => by
      rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply, hσ, hc]
  refine ⟨(MulEquiv.ofBijective f₀ hf₀).trans c, hf,
    v.map (E.baseChange _ (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) _ _),
    fun i => ?_⟩
  rw [hf i, ← hv i]
  have hcomm : ∀ x, (Braid.coverHomologyRep P 2 (QuotientGroup.mk
        ⟨φ * (Braid.halfTwist n i).1 * φ⁻¹, hφ.conj_mem (Braid.halfTwist n i).2⟩)).val.baseChange
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (E.toLinearMap.baseChange _ x) =
      E.toLinearMap.baseChange _ ((Braid.coverHomologyRep (Braid.standardPunctures n) 2
        (QuotientGroup.mk (Braid.halfTwist n i))).val.baseChange _ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, hE]
    | add a b ha hb => simp only [map_add, ha, hb]
  ext a b
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply]
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply]
  congr 2
  rw [LinearEquiv.symm_apply_eq]
  exact hcomm (v b)

end StandardForms.LawrenceKrammer
