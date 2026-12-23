import Canon.RepresentationTheory.GeometricLanglands.Oper.Action.LevelBundle.Sanity
import Mathlib.Algebra.Module.Torsion.Field

noncomputable section

open scoped LaurentSeries PowerSeries Polynomial

universe u

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

section Nilpotent

variable [LieRing.IsNilpotent H] (b : LieSubalgebra K L)

/-- A simple root spans part of `gr_1 𝔤`, its negative part of `gr_{-1} 𝔤`. -/
theorem rootSpace_le_heightGrading_one {α : H → K} (hα : α ∈ simpleRoots H b) :
    (rootSpace H α : Submodule K L) ≤ heightGrading H b 1 := by
  unfold heightGrading
  exact le_iSup_of_le (fun _ => ⟨α, hα⟩) (le_of_eq (by simp))

/-- The root space of the negative of a simple root lies in `gr_{-1} 𝔤`. -/
theorem rootSpace_neg_le_heightGrading_neg_one {α : H → K} (hα : α ∈ simpleRoots H b) :
    (rootSpace H (-α) : Submodule K L) ≤ heightGrading H b (-1) := by
  unfold heightGrading
  exact le_iSup_of_le (fun _ => ⟨α, hα⟩) (le_of_eq (by simp))

/-- A sum of two positive roots is not simple. -/
theorem add_notMem_simpleRoots {φ ψ : H → K} (hφ : φ ∈ positiveRoots H b)
    (hψ : ψ ∈ positiveRoots H b) : φ + ψ ∉ simpleRoots H b :=
  fun h => h.2 φ hφ ψ hψ rfl

/-- The filtration is decreasing: `𝔤_{n+1} ⊆ 𝔤_n`. -/
theorem heightFiltration_succ_le (n : ℤ) :
    heightFiltration H b (n + 1) ≤ heightFiltration H b n := by
  unfold heightFiltration
  exact iSup₂_mono' fun m hm => ⟨m, by omega, le_rfl⟩

end Nilpotent

variable [H.IsCartanSubalgebra] [IsNoetherian K L]

/-- `gr_0 𝔤 = 𝔥`. -/
theorem heightGrading_zero (b : LieSubalgebra K L) : heightGrading H b 0 = H.toSubmodule := by
  have : heightGrading H b 0 = (rootSpace H 0 : Submodule K L) := by
    unfold heightGrading
    apply le_antisymm
    · exact iSup_le fun f => le_of_eq (by simp)
    · exact le_iSup_of_le (fun i => absurd i.2 (by simp)) (le_of_eq (by simp))
  rw [this, rootSpace_zero_eq]
  try rfl

/-- With `𝔟 = 𝔥` there are no positive roots. -/
theorem positiveRoots_self : positiveRoots H H = ∅ := by
  ext χ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hχ, hne, hle⟩
  apply hne
  have hd := LieModule.disjoint_genWeightSpace K H L hχ
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  have h0 : (rootSpace H 0 : Submodule K L) = H.toSubmodule := by
    rw [rootSpace_zero_eq]
    try rfl
  rw [← LieSubmodule.toSubmodule_eq_bot]
  exact hd.eq_bot_of_le (hle.trans h0.ge)

/-- With `𝔟 = 𝔥` every nonzero graded piece vanishes. -/
theorem heightGrading_self_eq_bot (n : ℤ) (hn : n ≠ 0) : heightGrading H H n = ⊥ := by
  have : IsEmpty (Fin n.natAbs → simpleRoots H H) := isEmpty_fun.mpr
    ⟨⟨⟨0, Int.natAbs_pos.mpr hn⟩⟩, ⟨fun x => by
      obtain ⟨χ, hχ, _⟩ := x
      simp [positiveRoots_self] at hχ⟩⟩
  unfold heightGrading
  exact iSup_of_empty _

/-- With `𝔟 = 𝔥`, `𝔤_1 = 0`. -/
theorem heightFiltration_self_one : heightFiltration H H 1 = ⊥ := by
  unfold heightFiltration
  exact iSup₂_eq_bot.mpr fun m hm => heightGrading_self_eq_bot H m (by omega)

end LieAlgebra

namespace LaurentSeries

variable {R : Type u} [CommRing R]

/-- Elements of `Aut O(R)` preserve `R[[t]]`. -/
theorem coordAut_preserves_powerSeries {φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hφ : φ ∈ coordAut R)
    (f : R⸨X⸩) (hf : ∀ i < 0, f.coeff i = 0) : ∀ i < 0, (φ f).coeff i = 0 :=
  hφ.1.1 f hf

/-- Elements of `Aut O(R)` are continuous: `φ(t^k) ∈ t R[[t]]` for `k` large. -/
theorem coordAut_single_coeff_zero {φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hφ : φ ∈ coordAut R) :
    ∃ m : ℤ, ∀ k ≥ m, (φ (HahnSeries.single k 1)).coeff 0 = 0 := by
  obtain ⟨m, hm⟩ := hφ.1.2 1
  exact ⟨m, fun k hk => hm _ (fun i hi => HahnSeries.coeff_single_of_ne (by omega)) 0 one_pos⟩

end LaurentSeries

namespace AlgebraicGeometry

open HopfAlgebra

section Loop

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] (R : Type u)
  [CommRing R] [Algebra k R]

/-- `φ ∈ Aut O(R)` acts on a loop `g : Spec H → Spec R((t))` by composing with `φ`. -/
theorem loopAut_apply (φ : LaurentSeries.coordAut R) (g : LoopGroup k H R) (h : H) :
    ((loopAut k H R φ g : LoopGroup k H R) : WithConv (H →ₐ[k] R⸨X⸩)).ofConv h =
      (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) ((g : WithConv (H →ₐ[k] R⸨X⸩)).ofConv h) :=
  rfl

/-- `Aut O(R)` fixes the constant loops `G(R) ⊆ G(R((t)))`. -/
theorem loopAut_const (φ : LaurentSeries.coordAut R) (g : Points k H R) :
    loopAut k H R φ (pointsMap k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
      ((Algebra.ofId R R⟦X⟧).restrictScalars k)) g) =
      pointsMap k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
        ((Algebra.ofId R R⟦X⟧).restrictScalars k)) g := by
  refine Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun h => ?_
  exact (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).commutes ((g : WithConv (H →ₐ[k] R)).ofConv h)

/-- `Aut O(R)` preserves the arc group `G(R[[t]]) ⊆ G(R((t)))`. -/
theorem loopAut_arc (φ : LaurentSeries.coordAut R) (g : ArcGroup k H R) :
    ∃ g' : ArcGroup k H R,
      ArcGroup.toLoopGroup k H R g' = loopAut k H R φ (ArcGroup.toLoopGroup k H R g) :=
  ⟨pointsMap k H ((LaurentSeries.coordAutPowerSeries φ).restrictScalars k) g,
    Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun _ =>
      LaurentSeries.ofPowerSeries_coordAutPowerSeries φ _⟩

end Loop

/-- `t ↦ t` is a formal coordinate at `0` on the affine line. -/
theorem aeval_X_mem_formalCoordinates :
    (Polynomial.aeval (PowerSeries.X : ℚ⟦X⟧) : ℚ[X] →ₐ[ℚ] ℚ⟦X⟧) ∈
      formalCoordinates ℚ ℚ[X] ℚ := by
  simp only [formalCoordinates, Set.mem_ofPred_eq]
  exact (Ideal.eq_top_iff_one _).mpr <| Ideal.subset_span ⟨Polynomial.X, by simp⟩

/-- `t ↦ t²` is not a formal coordinate: its differential vanishes. -/
theorem aeval_X_sq_notMem_formalCoordinates :
    (Polynomial.aeval (PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ[X] →ₐ[ℚ] ℚ⟦X⟧) ∉
      formalCoordinates ℚ ℚ[X] ℚ := by
  intro h
  have : ∀ p : ℚ[X], PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.X ^ 2 : ℚ⟦X⟧) p) = 0 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_smul, ← pow_mul, PowerSeries.coeff_X_pow,
      if_neg (show (1 : ℕ) ≠ 2 * i by omega), smul_zero]
  have h' : Ideal.span (Set.range fun p : ℚ[X] =>
      PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.X ^ 2 : ℚ⟦X⟧) p)) = ⊤ := h
  rw [show (fun p : ℚ[X] => PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.X ^ 2 : ℚ⟦X⟧) p)) =
    fun _ => 0 from funext this, Set.range_const, Ideal.span_singleton_eq_top] at h'
  exact not_isUnit_zero h'

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {H : Type u}
  [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R] [Algebra k R]

namespace CoordinateLoopAction

variable (k B H R) in
/-- The trivial torsor `X^(R) × G(K)`, with `(g, φ)·(α, h) = (φ ∘ α, g · (φ · h))`: a second example,
on which `G(K)` does act freely. -/
def trivialTorsor : CoordinateLoopAction k B H R where
  M := formalCoordinates k B R × LoopGroup k H R
  mulAction :=
    { smul := fun s p => (coordAutSMul k B R s.right p.1, s.left * loopAut k H R s.right p.2)
      one_smul := fun p => Prod.ext (coordAutSMul_one p.1) (by
        change (1 : LoopGroup k H R) * loopAut k H R 1 p.2 = p.2
        rw [map_one, MulAut.one_apply, one_mul])
      mul_smul := fun s s' p => Prod.ext (coordAutSMul_mul _ _ p.1) (by
        change s.left * loopAut k H R s.right s'.left * loopAut k H R (s.right * s'.right) p.2 =
          s.left * loopAut k H R s.right (s'.left * loopAut k H R s'.right p.2)
        rw [map_mul, map_mul, MulAut.mul_apply, mul_assoc]) }
  coord := Prod.fst
  coord_inl := fun _ m => coordAutSMul_one m.1
  coord_inr := fun φ m b => ofPowerSeries_coordAutSMul φ m.1 b

/-- Every formal coordinate lies under a point of the trivial torsor. -/
theorem trivialTorsor_coord_surjective :
    Function.Surjective (trivialTorsor k B H R).coord :=
  fun α => ⟨(α, 1), rfl⟩

variable (A : CoordinateLoopAction k B H R)

/-- `(g, φ) ∈ Aut O ⋉ G(K)` moves the coordinate `α^*` of a point of `M^` to `φ ∘ α^*`. -/
theorem coord_smul (s : LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) (m : A.M)
    (b : B) : HahnSeries.ofPowerSeries ℤ R ((A.coord (s • m)).1 b) =
      (s.right : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R ((A.coord m).1 b)) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right s]
  rw [mul_smul (SemidirectProduct.inl s.left : LoopGroup k H R ⋊[loopAut k H R] _)
    (SemidirectProduct.inr s.right) m, A.coord_inl, A.coord_inr]

open scoped LaurentPolynomial in
/-- **The loop group need not act freely**: for the multiplicative group on the affine line, the
constant loop `-1` fixes a point of `M^(ℚ)`, the trivial torsor with its unit section. -/
theorem exists_ne_one_smul_eq : ∃ (A : CoordinateLoopAction.{0, 1} ℚ ℚ[X] ℚ[T;T⁻¹] ℚ)
    (g : LoopGroup ℚ ℚ[T;T⁻¹] ℚ) (m : A.M), g ≠ 1 ∧ (SemidirectProduct.inl g :
      LoopGroup ℚ ℚ[T;T⁻¹] ℚ ⋊[loopAut ℚ ℚ[T;T⁻¹] ℚ] LaurentSeries.coordAut ℚ) • m = m :=
  have ⟨_, _, _, _, g, m, h⟩ := ComplementaryLemmas.LevelBundleTests.exists_ne_one_smul_eq
  ⟨_, g, m, h⟩

end CoordinateLoopAction

end AlgebraicGeometry
