import Canon.Algebra.Vertex.Orbifold.SUTwo
import Canon.Algebra.Vertex.Orbifold.SUTwo.Sanity
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise

noncomputable section

open Complex Metric Quaternion Orbifold

namespace QT.Witnesses.Algebra.Vertex.Orbifold.SUTwo

/-- Equality on `G̃ = {±1}`, classically.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
instance decEqCentre : DecidableEq centreSubgroup := Classical.decEq _

/-- The centre `z = -1` as an element of `G̃ = {±1}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def cz : centreSubgroup := ⟨-1, Or.inr rfl⟩

/-- Every element of `G̃ = {±1}` is `1` or `z`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma centre_cases (h : centreSubgroup) : h = 1 ∨ h = cz := by
  rcases h with ⟨x, hx | hx⟩
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hx)

/-- `z ≠ 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma cz_ne_one : cz ≠ 1 := fun h =>
  one_ne_neg_one_sphere (congrArg Subtype.val h).symm

/-- `z² = 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma cz_mul_cz : cz * cz = 1 :=
  Subtype.ext (by show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg])

/-- `G̃ = {±1}` is commutative.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma centre_comm (a b : centreSubgroup) : a * b = b * a := by
  rcases centre_cases a with rfl | rfl <;> rcases centre_cases b with rfl | rfl <;>
    simp only [one_mul, mul_one]

/-- The sign of `h ∈ {±1}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sgn (h : centreSubgroup) : ℂ := if h = 1 then 1 else -1

/-- See `sgn`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_one : sgn 1 = 1 := if_pos rfl

/-- See `sgn`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_cz : sgn cz = -1 := if_neg cz_ne_one

/-- `sgn` is multiplicative.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_mul (a b : centreSubgroup) : sgn (a * b) = sgn a * sgn b := by
  rcases centre_cases a with rfl | rfl <;> rcases centre_cases b with rfl | rfl <;>
    norm_num [cz_mul_cz, sgn_one, sgn_cz]

/-- `sgn² = 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_mul_self (a : centreSubgroup) : sgn a * sgn a = 1 := by
  rw [← sgn_mul]
  rcases centre_cases a with rfl | rfl
  · rw [mul_one, sgn_one]
  · rw [cz_mul_cz, sgn_one]

/-- Basis labels `(t, m, n)`: `t = false` is `H_1` with `2J³ = m`, `t = true` is `H_z` with
`2J³ = 2m + 1`; `n(k)` is the number of oscillators `a_{-(k+1)}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
abbrev Label : Type := Bool × ℤ × (ℕ →₀ ℕ)

/-- The total space `W = H_1 ⊕ H_z`, with basis `Label`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
abbrev Space : Type := Label →₀ ℂ

/-- The group element labelling a sector: `1` or `z`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sectorOf (t : Bool) : centreSubgroup := if t then cz else 1

/-- The charge `2J³` of a basis state.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def twoJ (i : Label) : ℤ := if i.1 then 2 * i.2.1 + 1 else i.2.1

/-- The oscillator level `N = Σ (k+1) n(k)`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def level (n : ℕ →₀ ℕ) : ℕ := n.sum fun k j => (k + 1) * j

/-- The conformal weight `(J³)² + N` of a basis state (bosonization (6.73)).
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def weight (i : Label) : ℝ := (twoJ i : ℝ) ^ 2 / 4 + level i.2.2

/-- Pointwise scaling of coefficients.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma pointwise_apply (f : Label → ℂ) (v : Space) (i : Label) : (f • v) i = f i * v i := by
  rw [Finsupp.coe_pointwise_smul]; rfl

/-- The operator acting diagonally by `f` on the basis.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def diag (f : Label → ℂ) : Module.End ℂ Space where
  toFun v := f • v
  map_add' x y := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.add_apply, mul_add]
  map_smul' c v := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- See `diag`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_apply (f : Label → ℂ) (v : Space) (i : Label) : diag f v i = f i * v i :=
  pointwise_apply f v i

/-- Diagonal operators commute.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_commute (f f' : Label → ℂ) : Commute (diag f) (diag f') :=
  LinearMap.ext fun v => Finsupp.ext fun i => by
    simp only [Module.End.mul_apply, diag_apply]
    ring

/-- Diagonal operators preserve supports.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_mem_supported (f : Label → ℂ) {s : Set Label} {v : Space}
    (hv : v ∈ Finsupp.supported ℂ ℂ s) : diag f v ∈ Finsupp.supported ℂ ℂ s :=
  (Finsupp.mem_supported' ℂ _).2 fun i hi => by
    rw [diag_apply, (Finsupp.mem_supported' ℂ _).1 hv i hi, mul_zero]

/-- An involutive diagonal operator maps `supported s` onto itself.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma map_diag_supported (f : Label → ℂ) (hf : ∀ i, f i * f i = 1) (s : Set Label) :
    (Finsupp.supported ℂ ℂ s).map (diag f) = Finsupp.supported ℂ ℂ s := by
  refine le_antisymm ?_ fun v hv => ⟨diag f v, diag_mem_supported f hv, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact diag_mem_supported f hv
  · ext i
    rw [diag_apply, diag_apply, ← mul_assoc, hf, one_mul]

/-- The eigenspaces of a diagonal operator.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma eigenspace_diag (f : Label → ℂ) (μ : ℂ) :
    (diag f).eigenspace μ = Finsupp.supported ℂ ℂ {i | f i = μ} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Finsupp.mem_supported']
  refine ⟨fun h i hi => ?_, fun h => Finsupp.ext fun i => ?_⟩
  · have hi' := congrArg (· i) h
    simp only [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi'
    exact (mul_eq_mul_right_iff.1 hi').resolve_left hi
  · rw [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : f i = μ
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- The phase `h^{2J³}` of `h ∈ {±1}` on a basis state.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def phase (h : centreSubgroup) (i : Label) : ℂ := sgn h ^ (twoJ i).natAbs

/-- See `phase`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma phase_mul_self (h : centreSubgroup) (i : Label) : phase h i * phase h i = 1 := by
  rw [phase, ← mul_pow, sgn_mul_self, one_pow]

/-- The action of `G̃ = {±1}` on `W`: the centre acts by `(-1)^{2J³}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def rep : Representation ℂ centreSubgroup Space where
  toFun h := diag (phase h)
  map_one' := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (phase 1) v i = v i
    rw [diag_apply, phase, sgn_one, one_pow, one_mul]
  map_mul' a b := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (phase (a * b)) v i = diag (phase a) (diag (phase b) v) i
    rw [diag_apply, diag_apply, diag_apply, phase, phase, phase, sgn_mul, mul_pow, mul_assoc]

/-- The sector `H_g`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sector (g : centreSubgroup) : Submodule ℂ Space :=
  Finsupp.supported ℂ ℂ {i : Label | sectorOf i.1 = g}

/-- Finitely many oscillator states of bounded level.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma finite_level_le (K : ℕ) : {n : ℕ →₀ ℕ | level n ≤ K}.Finite := by
  classical
  let g : ℕ →₀ ℕ := ∑ x ∈ Finset.range K, Finsupp.single x K
  refine (Set.finite_Icc 0 g).subset fun n hn => ⟨fun _ => Nat.zero_le _, fun x => ?_⟩
  by_cases hx : n x = 0
  · rw [hx]; exact Nat.zero_le _
  have hle : (x + 1) * n x ≤ K := by
    refine le_trans ?_ hn
    exact Finset.single_le_sum (f := fun y => (y + 1) * n y) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hx)
  have hlt : x < K := by
    have := Nat.pos_of_ne_zero hx
    nlinarith
  have hg : g x = K := by
    simp only [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hlt)]
  rw [hg]
  nlinarith

/-- `|m| ≤ |2J³|`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma natAbs_le_twoJ (i : Label) : i.2.1.natAbs ≤ (twoJ i).natAbs := by
  unfold twoJ
  split_ifs <;> omega

/-- Finitely many basis states of each weight.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma finite_weight_eq (μ : ℂ) : {i : Label | (weight i : ℂ) = μ}.Finite := by
  refine ((Set.finite_univ (α := Bool)).prod ((Set.finite_Icc (-⌈4 * μ.re⌉) ⌈4 * μ.re⌉).prod
    (finite_level_le ⌊μ.re⌋₊))).subset fun i hi => ?_
  have hr : weight i = μ.re := by rw [← hi, Complex.ofReal_re]
  have hN : (level i.2.2 : ℝ) ≤ μ.re := by
    rw [← hr, weight]; nlinarith [sq_nonneg (twoJ i : ℝ)]
  have hq : (twoJ i : ℝ) ^ 2 ≤ 4 * μ.re := by
    rw [← hr, weight]; nlinarith [(level i.2.2).cast_nonneg (α := ℝ)]
  have hm : ((i.2.1.natAbs : ℤ) : ℝ) ≤ 4 * μ.re := by
    refine le_trans ?_ hq
    have h1 : (i.2.1.natAbs : ℤ) ≤ twoJ i ^ 2 :=
      le_trans (by exact_mod_cast natAbs_le_twoJ i) (Int.natAbs_le_self_sq (twoJ i))
    exact_mod_cast h1
  have hc : (i.2.1.natAbs : ℤ) ≤ ⌈4 * μ.re⌉ := by
    have := hm.trans (Int.le_ceil _)
    exact_mod_cast this
  refine ⟨Set.mem_univ _, ⟨by omega, by omega⟩, Nat.le_floor hN⟩

/-- The twisted sectors of the single-block model `[1] ⊕ [φ]` for `G̃ = {±1}`: `H_1` spanned by
the Fock states of charge `J³ ∈ ½ℤ`, `H_z = [φ]` by those of charge `J³ ∈ ½ + ℤ`, with
`L₀ = (J³)² + N`, `c = 1`, and `z` acting by `(-1)^{2J³}` (bosonization (6.73)).
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def singleBlockSectors : GradedTwistedSectors ℂ centreSubgroup Space where
  ρ := rep
  sector := sector
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun g => Finsupp.disjoint_supported_supported
      (s := {i : Label | sectorOf i.1 = g}) (t := {i : Label | sectorOf i.1 ≠ g})
      (Set.disjoint_left.2 fun _ h1 h2 => h2 h1) |>.mono_right
        (iSup₂_le fun j hj => Finsupp.supported_mono fun i (hi : sectorOf i.1 = j) => by
          rw [Set.mem_ofPred_eq, hi]; exact hj))
    (by
      refine eq_top_iff.2 ?_
      rw [← Finsupp.supported_univ, ← (Set.iUnion_eq_univ_iff (f := fun g :
        centreSubgroup => {i : Label | sectorOf i.1 = g})).2 fun i => ⟨sectorOf i.1, rfl⟩,
        Finsupp.supported_iUnion]
      exact le_rfl)
  map_sector g h := by
    rw [centre_comm h g, mul_inv_cancel_right]
    exact map_diag_supported (phase h) (phase_mul_self h) _
  L₀ := diag fun i => (weight i : ℂ)
  c := 1
  commute_L₀ h := diag_commute _ _
  le_comap_L₀ g _ hv := diag_mem_supported _ hv
  finiteDimensional g μ := by
    change FiniteDimensional ℂ ↥(sector g ⊓ (diag fun i => (weight i : ℂ)).eigenspace μ)
    rw [eigenspace_diag, sector, ← Finsupp.supported_inter]
    have : Finite ↥({i : Label | sectorOf i.1 = g} ∩ {i | (weight i : ℂ) = μ}) :=
      ((finite_weight_eq μ).subset Set.inter_subset_right).to_subtype
    exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp _).symm
  iSup_eigenspace g := by
    refine le_antisymm (iSup_le fun _ => inf_le_left) fun v hv => ?_
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem (weight i : ℂ)
      (Submodule.mem_inf.2 ⟨Finsupp.single_mem_supported ℂ _
        ((Finsupp.mem_supported ℂ v).1 hv hi), ?_⟩)
    change _ ∈ (diag fun i => (weight i : ℂ)).eigenspace _
    rw [eigenspace_diag]
    exact Finsupp.single_mem_supported ℂ _ rfl

/-- Characterisation: in `singleBlockSectors`, with the residual sign `ζ_z = -1`, the ground state
`|J³ = ½⟩` (the highest weight of `[φ]`, `L₀ = 1/4`) of the sector twisted by `z` survives the
projection. This is a statement about the graded sectors only: the traces and dimensions that
`SUTwoDoubledModel` also asks for are not proved here, so no inhabitant of it is given.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
theorem su2Model_phi_survives :
    sgn cz = -1 ∧
      Finsupp.single (true, 0, 0) 1 ∈ singleBlockSectors.sector cz ⊓
        Module.End.eigenspace (singleBlockSectors.ρ cz) (sgn cz) := by
  refine ⟨sgn_cz, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
  · exact Finsupp.single_mem_supported ℂ _ (show sectorOf true = cz from rfl)
  rw [Module.End.mem_eigenspace_iff]
  change diag (phase cz) (Finsupp.single (true, 0, 0) 1) =
    sgn cz • Finsupp.single (true, 0, 0) (1 : ℂ)
  ext i
  rw [diag_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : i = (true, 0, 0)
  · subst hi
    simp [phase, twoJ]
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false, mul_zero]

end QT.Witnesses.Algebra.Vertex.Orbifold.SUTwo
