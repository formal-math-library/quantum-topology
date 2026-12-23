import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.AffineChains

/-!
# Punctured flat boxes

A flat box minus the set is the union of four open convex pieces, on each of which one of the two
normal coordinates has a constant sign. Consecutive pieces meet in convex pieces, opposite ones
are disjoint, and loops through the four pieces exist arbitrarily close to each point of the set.

## Main results

* `Canon.IsFlatBox.exists_cyclicCover`
-/

noncomputable section

open Set Topology

namespace Canon

/-- Four open convex pieces in cyclic order, consecutive ones meeting in convex pieces and
opposite ones disjoint. -/
structure IsCyclicCover {W : Type*} [TopologicalSpace W] (U : Fin 4 → Set W) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  isConvexPiece : ∀ i, IsConvexPiece (U i)
  isConvexPiece_inter : ∀ i, IsConvexPiece (U i ∩ U (i + 1))
  inter_nonempty : ∀ i, (U i ∩ U (i + 1)).Nonempty
  disjoint : ∀ i, Disjoint (U i) (U (i + 2))

/-- A loop of four paths, the `i`-th one in the `i`-th piece. -/
def IsCyclicLoop {W : Type} [TopologicalSpace W] (U : Fin 4 → Set W)
    (γ : Fin 4 → SingularSimplex W 1) : Prop :=
  ∀ i, range (γ i) ⊆ U i ∧ γ i (simplexVertex 1) = γ (i + 1) (simplexVertex 0)

variable {X : Type} [TopologicalSpace X] {D V : Set X}

namespace IsFlatBox

variable {n : ℕ} {J : Fin n → Set ℝ} (e : V ≃ₜ Set.univ.pi J)

/-- The points of the complement of `D` in a box whose coordinates lie in `S`. -/
def coordPiece (D : Set X) (S : Set (Fin n → ℝ)) : Set ↥Dᶜ :=
  {y | ∃ h : (y : X) ∈ V, (e ⟨y, h⟩ : Fin n → ℝ) ∈ S}

lemma isOpen_coordPiece (hV : IsOpen V) {S : Set (Fin n → ℝ)} (hS : IsOpen S) :
    IsOpen (coordPiece e D S) := by
  have : coordPiece e D S = Subtype.val ⁻¹'
      (Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' S) : Set V)) := by
    ext y
    simp only [coordPiece, mem_ofPred_eq, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
  rw [this]
  exact (hV.isOpenMap_subtype_val _ ((hS.preimage continuous_subtype_val).preimage
    e.continuous)).preimage continuous_subtype_val

/-- A convex set of coordinates missing `D` gives a convex piece of the complement. -/
lemma isConvexPiece_coordPiece (hJ : ∀ i, Convex ℝ (J i)) {S : Set (Fin n → ℝ)}
    (hS : Convex ℝ S) (hSD : ∀ y : V, (e y : Fin n → ℝ) ∈ S → (y : X) ∉ D) :
    IsConvexPiece (coordPiece e D S) := by
  have hmem : ∀ z : ↥(Set.univ.pi J ∩ S), ((e.symm ⟨z.1, z.2.1⟩ : V) : X) ∈ Dᶜ :=
    fun z ↦ hSD _ (by simpa using z.2.2)
  refine ⟨n, Set.univ.pi J ∩ S, (convex_pi fun i _ ↦ hJ i).inter hS, ⟨{
    toFun := fun y ↦ ⟨(e ⟨y.1.1, y.2.choose⟩ : Fin n → ℝ), (e _).2, y.2.choose_spec⟩
    invFun := fun z ↦ ⟨⟨(e.symm ⟨z.1, z.2.1⟩ : V), hmem z⟩, (e.symm ⟨z.1, z.2.1⟩).2,
      by simpa using z.2.2⟩
    left_inv := fun y ↦ Subtype.ext (Subtype.ext (by simp))
    right_inv := fun z ↦ Subtype.ext (by simp)
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩⟩
  · exact (continuous_subtype_val.comp (e.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun y : coordPiece e D S ↦ y.2.choose))).subtype_mk _
  · exact ((continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z ↦ z.2.1))).subtype_mk hmem).subtype_mk _

/-- The half spaces cutting the four pieces: one of the coordinates `a`, `b` with a fixed sign. -/
def sideSet (a b : Fin n) : Fin 4 → Set (Fin n → ℝ) :=
  ![{z | 0 < z a}, {z | 0 < z b}, {z | z a < 0}, {z | z b < 0}]

/-- The coordinates of the corners of a loop around a point with normal coordinates zero. -/
def corner (c : Fin n → ℝ) (a b : Fin n) (ε : ℝ) (i : Fin 4) : Fin n → ℝ :=
  Function.update (Function.update c a (![ε, ε, -ε, -ε] i)) b (![-ε, ε, ε, -ε] i)

/-- A flat box minus `D` has a cyclic cover, with loops close to every point of `D` in the box. -/
theorem exists_cyclicCover (h : IsFlatBox D V) (hne : (V ∩ D).Nonempty) :
    ∃ U : Fin 4 → Set ↥Dᶜ, IsCyclicCover U ∧ ⋃ i, U i = Subtype.val ⁻¹' V ∧
      ∀ x ∈ V ∩ D, ∀ O ∈ 𝓝 x, ∃ γ, IsCyclicLoop U γ ∧ ∀ i, range (γ i) ⊆ Subtype.val ⁻¹' O := by
  obtain ⟨hV, n, J, a, b, e, hab, hJ, hJa, hJb, hD⟩ := h
  set U : Fin 4 → Set ↥Dᶜ := fun i ↦ coordPiece e D (sideSet a b i)
  have hSopen : ∀ i, IsOpen (sideSet a b i) := by
    intro i
    fin_cases i <;> simp only [sideSet]
    exacts [isOpen_lt continuous_const (continuous_apply a),
      isOpen_lt continuous_const (continuous_apply b),
      isOpen_lt (continuous_apply a) continuous_const,
      isOpen_lt (continuous_apply b) continuous_const]
  have hSconv : ∀ i, Convex ℝ (sideSet a b i) := by
    intro i
    fin_cases i <;> simp only [sideSet]
    exacts [convex_halfSpace_gt (LinearMap.proj a : (Fin n → ℝ) →ₗ[ℝ] ℝ).isLinear 0,
      convex_halfSpace_gt (LinearMap.proj b : (Fin n → ℝ) →ₗ[ℝ] ℝ).isLinear 0,
      convex_halfSpace_lt (LinearMap.proj a : (Fin n → ℝ) →ₗ[ℝ] ℝ).isLinear 0,
      convex_halfSpace_lt (LinearMap.proj b : (Fin n → ℝ) →ₗ[ℝ] ℝ).isLinear 0]
  have hSD : ∀ i, ∀ y : V, (e y : Fin n → ℝ) ∈ sideSet a b i → (y : X) ∉ D := by
    intro i y hy hyD
    obtain ⟨ha, hb⟩ := (hD y).1 hyD
    fin_cases i <;> simp [sideSet, ha, hb] at hy
  -- loops close to a point of `D`
  have hloop : ∀ x ∈ V ∩ D, ∀ O ∈ 𝓝 x,
      ∃ γ, IsCyclicLoop U γ ∧ ∀ i, range (γ i) ⊆ Subtype.val ⁻¹' O := by
    rintro x ⟨hxV, hxD⟩ O hO
    set c : Fin n → ℝ := (e ⟨x, hxV⟩ : Fin n → ℝ)
    obtain ⟨hca, hcb⟩ := (hD ⟨x, hxV⟩).1 hxD
    have hO' : (fun z : Set.univ.pi J ↦ ((e.symm z : V) : X)) ⁻¹' O ∈ 𝓝 (e ⟨x, hxV⟩) :=
      (continuous_subtype_val.comp e.symm.continuous).continuousAt.preimage_mem_nhds (by simpa)
    obtain ⟨O', hO'n, hO'sub⟩ := mem_nhds_induced _ _ _ |>.1 hO'
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO'n
    obtain ⟨δa, hδa, hballa⟩ := Metric.mem_nhds_iff.1 hJa
    obtain ⟨δb, hδb, hballb⟩ := Metric.mem_nhds_iff.1 hJb
    set ε := min δ (min δa δb) / 2
    have hε : 0 < ε := half_pos (lt_min hδ (lt_min hδa hδb))
    have hlt : ε < δ ∧ ε < δa ∧ ε < δb := by
      have h1 : ε < min δ (min δa δb) := half_lt_self (lt_min hδ (lt_min hδa hδb))
      simpa [lt_min_iff] using h1
    let C : Set (Fin n → ℝ) :=
      {z | (∀ i, i ≠ a → i ≠ b → z i = c i) ∧ z a ∈ Icc (-ε) ε ∧ z b ∈ Icc (-ε) ε}
    have hCconv : Convex ℝ C := by
      intro u hu v hv s t hs ht hst
      refine ⟨fun i hia hib ↦ ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, hu.1 i hia hib, hv.1 i hia hib, ← add_smul, hst,
          one_smul]
      · exact convex_Icc _ _ hu.2.1 hv.2.1 hs ht hst
      · exact convex_Icc _ _ hu.2.2 hv.2.2 hs ht hst
    have hCJ : C ⊆ Set.univ.pi J := fun z hz i _ ↦ by
      rcases eq_or_ne i a with rfl | hia
      · exact hballa (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
                         exact (abs_le.2 hz.2.1).trans_lt hlt.2.1)
      rcases eq_or_ne i b with rfl | hib
      · exact hballb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
                         exact (abs_le.2 hz.2.2).trans_lt hlt.2.2)
      · rw [hz.1 i hia hib]; exact (e ⟨x, hxV⟩).2 i trivial
    have hCO : ∀ z (hz : z ∈ C), ((e.symm ⟨z, hCJ hz⟩ : V) : X) ∈ O := fun z hz ↦ by
      refine hO'sub (a := ⟨z, hCJ hz⟩) (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      rcases eq_or_ne i a with rfl | hia
      · show dist (z i) (c i) < δ
        rw [show c i = 0 from hca, Real.dist_eq, sub_zero]
        exact (abs_le.2 hz.2.1).trans_lt hlt.1
      rcases eq_or_ne i b with rfl | hib
      · show dist (z i) (c i) < δ
        rw [show c i = 0 from hcb, Real.dist_eq, sub_zero]
        exact (abs_le.2 hz.2.2).trans_lt hlt.1
      · show dist (z i) (c i) < δ
        rw [hz.1 i hia hib, dist_self]; exact hδ
    set q := corner c a b ε
    have hqa : ∀ i, q i a = ![ε, ε, -ε, -ε] i := fun i ↦ by
      simp [q, corner, Function.update_of_ne hab]
    have hqb : ∀ i, q i b = ![-ε, ε, ε, -ε] i := fun i ↦ by simp [q, corner]
    have hqC : ∀ i, q i ∈ C := fun i ↦ by
      refine ⟨fun j hja hjb ↦ ?_, ?_, ?_⟩
      · simp [q, corner, Function.update_of_ne hja, Function.update_of_ne hjb]
      · rw [hqa]; fin_cases i <;> simp [hε.le]
      · rw [hqb]; fin_cases i <;> simp [hε.le]
    have hqS : ∀ i, q i ∈ sideSet a b i ∧ q (i + 1) ∈ sideSet a b i := fun i ↦ by
      fin_cases i <;> simp [sideSet, hqa, hqb, hε]
    let seg : Fin 4 → ClosedSimplex 1 → Fin n → ℝ := fun i t ↦ t 0 • q i + t 1 • q (i + 1)
    have hsegC : ∀ i t, seg i t ∈ C ∩ sideSet a b i := fun i t ↦
      (hCconv.inter (hSconv i)) ⟨hqC i, (hqS i).1⟩ ⟨hqC _, (hqS i).2⟩ (stdSimplex.zero_le t 0)
        (stdSimplex.zero_le t 1) (stdSimplex.add_eq_one t)
    let pt : Fin 4 → ClosedSimplex 1 → V := fun i t ↦ e.symm ⟨seg i t, hCJ (hsegC i t).1⟩
    have hept : ∀ i t, (e (pt i t) : Fin n → ℝ) = seg i t := fun i t ↦ by simp [pt]
    have hptD : ∀ i t, ((pt i t : V) : X) ∈ Dᶜ := fun i t ↦
      hSD i _ (by rw [hept]; exact (hsegC i t).2)
    have hsegc : ∀ i, Continuous (seg i) := fun i ↦
      (((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).add
        (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)
    let γ : Fin 4 → SingularSimplex ↥Dᶜ 1 := fun i ↦
      ⟨fun t ↦ ⟨pt i t, hptD i t⟩, (continuous_subtype_val.comp
        (e.symm.continuous.comp ((hsegc i).subtype_mk _))).subtype_mk _⟩
    refine ⟨γ, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(pt i t).2, by
        show (e (pt i t) : Fin n → ℝ) ∈ _
        rw [hept]; exact (hsegC i t).2⟩
    · refine Subtype.ext ?_
      show ((pt i (simplexVertex 1) : V) : X) = (pt (i + 1) (simplexVertex 0) : V)
      refine congrArg Subtype.val (congrArg e.symm (Subtype.ext ?_))
      simp [seg, simplexVertex]
    · rintro _ ⟨t, rfl⟩
      exact hCO _ (hsegC i t).1
  refine ⟨U, ⟨fun i ↦ isOpen_coordPiece e hV (hSopen i),
    fun i ↦ isConvexPiece_coordPiece e hJ (hSconv i) (hSD i), fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    ?_, hloop⟩
  · have : U i ∩ U (i + 1) = coordPiece e D (sideSet a b i ∩ sideSet a b (i + 1)) := by
      ext y
      exact ⟨fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h, h1, h2⟩, fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, h1⟩, h, h2⟩⟩
    rw [this]
    exact isConvexPiece_coordPiece e hJ ((hSconv i).inter (hSconv _)) fun y hy ↦ hSD i y hy.1
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨γ, hγ, -⟩ := hloop x hx univ Filter.univ_mem
    exact ⟨γ i (simplexVertex 1), (hγ i).1 ⟨_, rfl⟩,
      (hγ i).2 ▸ (hγ (i + 1)).1 ⟨_, rfl⟩⟩
  · rw [Set.disjoint_left]
    rintro y ⟨h1, h⟩ ⟨h2, h'⟩
    fin_cases i <;> simp [sideSet] at h h' <;> linarith
  · ext y
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun ⟨i, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
    have hy' : ¬ ((e ⟨y, hy⟩ : Fin n → ℝ) a = 0 ∧ (e ⟨y, hy⟩ : Fin n → ℝ) b = 0) :=
      fun h ↦ y.2 ((hD ⟨y, hy⟩).2 h)
    rcases lt_trichotomy ((e ⟨y, hy⟩ : Fin n → ℝ) a) 0 with h | h | h
    · exact ⟨2, hy, by simpa [sideSet] using h⟩
    · rcases lt_trichotomy ((e ⟨y, hy⟩ : Fin n → ℝ) b) 0 with h' | h' | h'
      · exact ⟨3, hy, by simpa [sideSet] using h'⟩
      · exact absurd ⟨h, h'⟩ hy'
      · exact ⟨1, hy, by simpa [sideSet] using h'⟩
    · exact ⟨0, hy, by simpa [sideSet] using h⟩

end IsFlatBox

end Canon
