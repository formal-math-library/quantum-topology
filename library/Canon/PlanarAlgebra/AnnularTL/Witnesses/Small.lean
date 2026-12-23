import Canon.PlanarAlgebra.AnnularTL.Witnesses.Sign
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Spin
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Corners
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Further representations for the tests

Beside the sign representation of `Witnesses/Sign.lean`: at loop value zero there are shaded
representations that live on the boundaries without marked points only, every closed curve acting
as zero. A representation restricts to the vectors that all diagrams carry into given closed
subspaces.
-/

namespace AnnularTL.Witnesses

universe u

/-- Two annuli glued along a circle with points, with nothing on the outer boundaries, form a
closed curve: otherwise both constant colourings by two colours would be the only one. -/
theorem exists_circle {p : ℕ} (hp : 0 < p) (E : Diagram p 0) (D : Diagram 0 p) :
    E.circles D ≠ 0 ∨ (E.comp D).loops ≠ 0 := by
  by_contra h
  simp only [Diagram.circles, Diagram.comp, not_or, not_not] at h
  have hc := (card_middle (d := 2) E D (fun i => i.elim0) (fun i => i.elim0)).1
    (fun x => by rcases x with x | x <;> exact x.elim0)
  rw [h.1, show Gluing.essentialCircles E D = 0 by omega, add_zero, pow_zero,
    Nat.card_eq_one_iff_unique] at hc
  have hk : ∀ i : Fin 2,
      Keeps (Winding.wind D) (Sum.elim (fun i : Fin 0 => i.elim0) fun _ => i) ∧
        Keeps (Winding.wind E) (Sum.elim (fun _ => i) fun i : Fin 0 => i.elim0) := fun i => by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rcases x with x | x
      · exact x.elim0
      · rcases (Winding.wind D (Sum.inr x)).1 with y | y
        · exact y.elim0
        · rfl
    · rcases x with x | x
      · rcases (Winding.wind E (Sum.inl x)).1 with y | y
        · rfl
        · exact y.elim0
      · exact x.elim0
  obtain ⟨hs, -⟩ := hc
  have e := congrArg Subtype.val (@Subsingleton.elim _ hs
    ⟨fun _ => (0 : Fin 2), hk 0⟩ ⟨fun _ => (1 : Fin 2), hk 1⟩)
  exact absurd (congrFun e ⟨0, hp⟩) (by simp)

/-- The coefficient of a diagram in the representations on the empty boundaries. -/
def emptyCoeff {n p : ℕ} (D : Diagram n p) : ℂ :=
  if n = 0 ∧ p = 0 ∧ D.loops = 0 then 1 else 0

/-- The subspaces of a given space at the boundaries: `S s` at the empty one next to shading
`s`, zero elsewhere. -/
abbrev emptyPart {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Bool → Submodule ℂ H) : ShadedObj → Submodule ℂ H
  | .empty s => S s
  | .marked _ => ⊥

/-- The representation at loop value zero on given closed subspaces at the two empty boundaries,
in which every diagram with a closed curve or with marked points acts as zero. -/
noncomputable def emptyRep {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Bool → Submodule ℂ H) (hS : ∀ s, IsClosed (S s : Set H)) :
    ShadedRep.{u} 0 where
  space x := emptyPart S x
  completeSpace x := by
    refine (completeSpace_coe_iff_isComplete).2 (IsClosed.isComplete ?_)
    rcases x with s | k
    · exact hS s
    · simp
  map {x y} D := ((emptyCoeff D.1) • (emptyPart S x).subtypeL).codRestrict (emptyPart S y) fun v => by
    show emptyCoeff D.1 • (v : H) ∈ emptyPart S y
    unfold emptyCoeff
    split_ifs with h
    · rcases x with s | k
      · rcases y with s' | k'
        · have := (ShadedDiagram.exists_eq_concentric D).2
          rw [h.2.2] at this
          obtain rfl : s = s' := by simpa using this
          rw [one_smul]
          exact v.2
        · exact absurd h.2.1 (by simp [ShadedObj.weight])
      · exact absurd h.1 (by simp [ShadedObj.weight])
    · simp
  map_eq_of_looselyEquivalent D D' := by
    rintro ⟨c, h⟩
    have e : emptyCoeff D'.1 = emptyCoeff D.1 := by rw [← h]; rfl
    ext v
    show emptyCoeff D.1 • (v : H) = emptyCoeff D'.1 • (v : H)
    rw [e]
  map_id x _ := by
    ext v
    show emptyCoeff (Diagram.id x.size) • (v : H) = (v : H)
    rcases x with s | k
    · simp [emptyCoeff, Diagram.id, ShadedObj.weight]
    · simp [(Submodule.mem_bot ℂ).1 v.2]
  map_comp {x y z} E D _ := by
    ext v
    show emptyCoeff E.1 • emptyCoeff D.1 • (v : H) =
      ((0 : ℝ) : ℂ) ^ E.1.circles D.1 • emptyCoeff (E.1.comp D.1) • (v : H)
    rw [smul_smul, smul_smul]
    congr 1
    by_cases hx : x.size = 0 ∧ z.size = 0
    swap
    · have h₁ : emptyCoeff E.1 * emptyCoeff D.1 = 0 := by
        simp only [emptyCoeff]; split_ifs <;> simp_all
      rw [h₁, emptyCoeff, if_neg (by tauto), mul_zero]
    rcases x with a | a
    swap
    · exact absurd hx.1 (Nat.mul_pos Nat.two_pos a.pos).ne'
    rcases z with b | b
    swap
    · exact absurd hx.2 (Nat.mul_pos Nat.two_pos b.pos).ne'
    rcases y with s | k
    · have h0 : Gluing.contractibleCircles E.1 D.1 = 0 ∧ Gluing.essentialCircles E.1 D.1 = 0 :=
        ⟨Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i => i.elim0),
          Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i => i.elim0)⟩
      simp only [Diagram.circles, h0.1, pow_zero, one_mul]
      have key : ∀ l m : ℕ, (if l = 0 then (1 : ℂ) else 0) * (if m = 0 then 1 else 0) =
          if m + l = 0 then 1 else 0 := by
        intro l m
        rcases l with _ | l <;> rcases m with _ | m <;> simp
      have coeff : ∀ {x y : Bool}
          (F : Diagram (ShadedObj.empty x).size (ShadedObj.empty y).size),
          emptyCoeff F = if F.loops = 0 then 1 else 0 := fun F => by
        simp [emptyCoeff, ShadedObj.weight]
      rw [coeff, coeff, coeff, key]
      simp [Diagram.comp, h0.2]
    · have hp : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
      have h₁ : emptyCoeff E.1 = 0 := if_neg fun h => hp.ne' h.1
      rw [h₁, zero_mul]
      rcases exists_circle hp E.1 D.1 with h | h
      · simp only [Complex.ofReal_zero]
        exact (mul_eq_zero_of_left (zero_pow h) _).symm
      · rw [emptyCoeff, if_neg fun hh => h hh.2.2, mul_zero]
  inner_map {x y} D _ v w := by
    show inner ℂ (emptyCoeff D.1 • (v : H)) (w : H) =
      inner ℂ (v : H) (emptyCoeff D.1.adjoint • (w : H))
    have e : emptyCoeff D.1.adjoint = emptyCoeff D.1 := by
      simp [emptyCoeff, Diagram.adjoint, and_left_comm]
    rw [e, inner_smul_left, inner_smul_right]
    simp only [emptyCoeff]
    split_ifs <;> simp

/-- The vectors at `x` that every shaded diagram carries into the given subspaces. -/
def carried {δ : ℝ} (V : ShadedRep.{u} δ) (P : ∀ y, Submodule ℂ (V.space y)) (x : ShadedObj) :
    Submodule ℂ (V.space x) :=
  ⨅ y, ⨅ D : ShadedDiagram x y, (P y).comap (V.map D : V.space x →ₗ[ℂ] V.space y)

/-- The representation on the vectors that every diagram carries into given closed subspaces. -/
noncomputable def carriedRep {δ : ℝ} (V : ShadedRep.{u} δ) (P : ∀ y, Submodule ℂ (V.space y))
    (hP : ∀ y, IsClosed (P y : Set (V.space y))) : ShadedRep.{u} δ where
  space x := carried V P x
  completeSpace x := by
    refine (completeSpace_coe_iff_isComplete).2 (IsClosed.isComplete ?_)
    simp only [carried, Submodule.coe_iInf]
    exact isClosed_iInter fun y => isClosed_iInter fun D => (hP y).preimage (V.map D).continuous
  map {x y} D := ((V.map D).comp (carried V P x).subtypeL).codRestrict (carried V P y) fun v => by
    simp only [carried, Submodule.mem_iInf, Submodule.mem_comap]
    intro z E
    have hv := v.2
    simp only [carried, Submodule.mem_iInf, Submodule.mem_comap] at hv
    show V.map E (V.map D (v : V.space x)) ∈ P z
    have h := DFunLike.congr_fun (V.map_comp E D (E.2.comp D.2)) (v : V.space x)
    rw [show V.map E (V.map D (v : V.space x)) = _ from h]
    exact (P z).smul_mem _ (hv z ⟨E.1.comp D.1, E.2.comp D.2⟩)
  map_eq_of_looselyEquivalent D D' h := by
    ext v
    exact DFunLike.congr_fun (V.map_eq_of_looselyEquivalent D D' h) _
  map_id x h := by
    ext v
    exact DFunLike.congr_fun (V.map_id x h) _
  map_comp E D h := by
    ext v
    exact DFunLike.congr_fun (V.map_comp E D h) _
  inner_map D h v w := V.inner_map D h (v : V.space _) (w : V.space _)

end AnnularTL.Witnesses
