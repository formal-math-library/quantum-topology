import Canon.Published3.LambdaLattice.CompatibleTrace
import Canon.Lemmas.Checks.Witnesses.NotExtremal
import Canon.Lemmas.LambdaLattice.Trivial
import Canon.Lemmas.LambdaLattice.Weighted
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Published.Subfactor.UnderlyingLattice
import Canon.Subfactor.Witnesses.RelativeCommutantTracial

/-!
# Tests for compatible traces on λ-lattices of commuting squares

* The trace of a tracial λ-lattice is compatible with the commuting squares beneath it, and a
  λ-lattice of commuting squares has no second compatible trace.
* A trace is compatible exactly when it is the trace of a tracial λ-lattice over the commuting
  squares, and this tracial λ-lattice is then the only one.
* The tensor powers of `M₂(ℂ)` with weighted expectations have a compatible trace only when the
  weights are equal.
* The relative commutants of a subfactor that is not extremal have a faithful tracial state that
  all the horizontal expectations preserve and that is not compatible.
-/

namespace Published3.TracialLattice.Sanity

open Subfactor Published.Subfactor

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A compatible trace is a trace in the sense of the lemmas on λ-lattices, and conversely. -/
theorem isCompatibleTrace_iff_isTrace (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) :
    IsCompatibleTrace L tr ↔ L.IsTrace tr := by
  constructor
  · rintro ⟨⟨h₁, h₂, -, h₃⟩, hR, hL⟩
    refine ⟨h₁, h₂, fun x hx => ?_, hR, hL⟩
    obtain ⟨h0, h1⟩ := Complex.lt_def.1 (h₃ x hx)
    exact ⟨(tr (star x * x)).re, h0, Complex.ext rfl h1.symm⟩
  · intro h
    refine ⟨⟨h.tr_one, h.tr_mul_comm, h.toLambdaLattice.tr_star, fun x hx => ?_⟩, h.tr_condR,
      h.tr_condL⟩
    obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos x hx
    rw [hr']
    exact Complex.zero_lt_real.2 hr

/-- Example. The trace of a tracial λ-lattice is compatible with the λ-lattice of commuting squares
beneath it. -/
theorem isCompatibleTrace_tr (K : LambdaLattice 𝔄) :
    IsCompatibleTrace K.toCommutingSquareLattice K.tr :=
  (isCompatibleTrace_iff_isTrace _ _).2 K.isTrace_toCommutingSquareLattice

/-- Property. A λ-lattice of commuting squares has at most one compatible trace. -/
theorem eq_of_isCompatibleTrace (L : CommutingSquareLattice 𝔄) (tr tr' : 𝔄 →ₗ[ℂ] ℂ)
    (h : IsCompatibleTrace L tr) (h' : IsCompatibleTrace L tr') : tr = tr' :=
  ((isCompatibleTrace_iff_isTrace L tr).1 h).eq ((isCompatibleTrace_iff_isTrace L tr').1 h')

/-- Property. A trace is compatible with the commuting squares exactly when it is the trace of a
tracial λ-lattice whose underlying lattice they are. There is only one such tracial λ-lattice. -/
theorem isCompatibleTrace_iff_existsUnique (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) :
    IsCompatibleTrace L tr ↔ ∃! K, IsUnderlyingLattice L K ∧ K.tr = tr := by
  rw [isCompatibleTrace_iff_isTrace]
  constructor
  · intro h
    refine ⟨h.toLambdaLattice, ⟨⟨fun _ _ => rfl, fun _ => rfl, rfl,
      fun i j x => ((h.cond_eq_er x.2).trans (L.er_eq x.2)).symm,
      fun i j x => ((h.cond_eq_el x.2).trans (L.el_eq x.2)).symm⟩, rfl⟩, fun K hK => ?_⟩
    exact LambdaLattice.eq_of_alg_eq_of_e_eq (fun i j => (hK.1.alg_eq i j).symm)
      fun j => (hK.1.e_eq j).symm
  · rintro ⟨K, ⟨h, rfl⟩, -⟩
    refine ⟨K.tr_one, K.tr_mul_comm, K.tr_star_mul_self_pos, fun i j x => ?_, fun i j x => ?_⟩
    · rw [h.condR_eq, K.tr_cond]
    · rw [h.condL_eq, K.tr_cond]

/-- Example and non-example. In the tensor powers of `M₂(ℂ)`, let the expectations integrate out
the last site against the weights `1 - t`, `t` and the first site against the weights `t`, `1 - t`.
These commuting squares have a compatible trace exactly for `t = 1/2`. -/
theorem exists_isCompatibleTrace_weighted_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∃ tr, IsCompatibleTrace (CommutingSquareLattice.weighted t ht ht') tr) ↔ t = 1 / 2 := by
  simp only [isCompatibleTrace_iff_isTrace]
  exact CommutingSquareLattice.exists_isTrace_weighted_iff ht ht'

/-- Value. On the trivial λ-lattice, of modulus `1` and on `ℂ`, the only compatible trace is the
identity. -/
theorem isCompatibleTrace_trivial_iff (tr : ℂ →ₗ[ℂ] ℂ) :
    IsCompatibleTrace LambdaLattice.trivial.toCommutingSquareLattice tr ↔ tr = LinearMap.id :=
  ⟨fun h => eq_of_isCompatibleTrace _ _ _ h (isCompatibleTrace_tr LambdaLattice.trivial),
    fun h => h ▸ isCompatibleTrace_tr LambdaLattice.trivial⟩

/-- Non-example. It is not enough that the horizontal expectations preserve the trace. For the
relative commutants of a subfactor that is not extremal they preserve the trace of the Jones tower,
and the vertical expectations do not. -/
theorem exists_not_isCompatibleTrace :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ), tr.IsFaithfulTracialState ∧
        (∀ i j (x : L.alg i (j + 1)), tr (L.condR i j x) = tr x) ∧ ¬ IsCompatibleTrace L tr := by
  obtain ⟨N, M, hN, hM, hNM, hidx, hne⟩ := Checks.exists_not_isExtremal (r := 5) (by norm_num)
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM (by rw [hidx]; simp)
  have h := hJ.isAlgebraic
  have hpos : ∀ x : Tower.relativeCommutantUnion T, x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Tower.latticeTr T tr (star x * x) = r := fun x hx => by
    obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 x.2
    exact h.tr_star_mul_self_pos j x (Tower.mem_of_mem_relativeCommutant hj)
      fun h0 => hx (Subtype.ext h0)
  refine ⟨Tower.relativeCommutantUnion T, inferInstance, inferInstance, inferInstance,
    inferInstance, Tower.lattice hJ, Tower.latticeTr T tr, ⟨h.tr_one, fun x y => ?_, fun x => ?_,
      fun x hx => ?_⟩, fun i j x => ?_, fun hc => hne ?_⟩
  · obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 x.2
    obtain ⟨l, hl⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 y.2
    exact h.tr_mul_comm (max j l) x
      (h.mono_le (le_max_left j l) (Tower.mem_of_mem_relativeCommutant hj)) y
      (h.mono_le (le_max_right j l) (Tower.mem_of_mem_relativeCommutant hl))
  · obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff h).1 x.2
    exact Subfactor.IsAlgebraicJonesTower.tr_star h (Tower.mem_of_mem_relativeCommutant hj)
  · obtain ⟨r, hr, hr'⟩ := hpos x hx
    rw [hr']
    exact Complex.zero_lt_real.2 hr
  · exact Tower.tr_cexp h (Tower.mem_of_mem_relativeCommutant (Tower.mem_latticeAlg.1 x.2))
  · have hK := (isCompatibleTrace_iff_isTrace _ _).1 hc
    exact Tower.isExtremal_of_matching (G := hK.toLambdaLattice) hJ (StarAlgEquiv.refl ℂ _)
      (fun i j x => Tower.mem_latticeAlg) (fun _ => rfl) fun _ => rfl

end Published3.TracialLattice.Sanity
