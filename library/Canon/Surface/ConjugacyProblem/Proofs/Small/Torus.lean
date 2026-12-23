/-
The conjugacy problem of a listed torus.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Search
import Canon.Surface.ConjugacyProblem.Proofs.Double.Closed

/-!
# The torus

The group of the torus is `ℤ²` by the exponent sums, so its automorphisms are the invertible
integer matrices and two mapping classes of a listed torus are conjugate exactly when the
matrices of exponent sums of their image words are conjugate in `GL (Fin 2) ℤ`.

* `torusMatrix`, `torusAnswer`: the matrix of image words and the answer from two of them.
* `computable_torusAnswer`: the answer is computable.
* `isConj_iff_torusAnswer`: the answer is correct on a listed torus.
-/

open Matrix Manifold3 Homeomorph
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement

namespace NormalSurfaces.Conjugacy

/-- The exponent sum of the generator of the number in the word. -/
def exponentSum (k : ℕ) (w : GenWord) : ℤ :=
  (w.map fun p => bif decide (p.1 = k) then bif p.2 then 1 else -1 else 0).sum

/-- The matrix of two image words: the exponent sums of each form a column. -/
def torusMatrix (h : List GenWord) : ℤ × ℤ × ℤ × ℤ :=
  (exponentSum 0 (h.getD 0 []), exponentSum 0 (h.getD 1 []), exponentSum 1 (h.getD 0 []),
    exponentSum 1 (h.getD 1 []))

/-- The answer from the image words of two automorphisms of the group of the torus. -/
def torusAnswer (h h' : List GenWord) : Bool :=
  torusConjTest (torusMatrix h, torusMatrix h')

/-- Exponent sums are computed primitive recursively. -/
theorem primrec_exponentSum (k : ℕ) : Primrec (exponentSum k) := by
  have hterm : Primrec fun p : ℕ × Bool =>
      bif decide (p.1 = k) then bif p.2 then (1 : ℤ) else -1 else 0 :=
    Primrec.cond (Primrec.eq.comp Primrec.fst (Primrec.const k)).decide
      (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const (-1))) (Primrec.const 0)
  exact (Primrec.list_foldr (Primrec.list_map Primrec.id (hterm.comp Primrec.snd).to₂)
    (Primrec.const 0) (h := fun _ q => q.1 + q.2)
    (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun w => by simp [exponentSum, List.sum_eq_foldr]

/-- The answer of the torus is computable. -/
theorem computable_torusAnswer {α : Type*} [Primcodable α] {h h' : α → List GenWord}
    (hh : Computable h) (hh' : Computable h') :
    Computable fun a => torusAnswer (h a) (h' a) := by
  have key : ∀ {h : α → List GenWord}, Computable h → Computable fun a => torusMatrix (h a) :=
    fun hh =>
      have e k j := (primrec_exponentSum k).to_comp.comp
        (computable_getD [] hh (Computable.const j))
      (e 0 0).pair ((e 0 1).pair ((e 1 0).pair (e 1 1)))
  exact primrec_torusConjTest.to_comp.comp ((key hh).pair (key hh'))

/-- The group of the torus is `ℤ²`, the coordinates being the exponent sums. -/
theorem exists_mulEquiv_exponentSum :
    ∃ E : SurfaceGroup 1 ≃* Multiplicative (Fin 2 → ℤ),
      ∀ w, (E (surfaceVal 1 w)).toAdd = fun i : Fin 2 => exponentSum i w := by
  let f : Fin 1 × Fin 2 → Multiplicative (Fin 2 → ℤ) := fun p =>
    Multiplicative.ofAdd (Pi.single p.2 1)
  have hw : orientableWord 1 =
      ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)), FreeGroup.of ((0 : Fin 1), (1 : Fin 2))⁆ := by
    simp [orientableWord]
  let p : SurfaceGroup 1 →* Multiplicative (Fin 2 → ℤ) := PresentedGroup.toGroup (f := f) (by
    simp [hw, commutatorElement_eq_one_iff_mul_comm, mul_comm])
  set u : SurfaceGroup 1 := PresentedGroup.of (0, 0)
  set v : SurfaceGroup 1 := PresentedGroup.of (0, 1)
  have huv : Commute u v := by
    refine commutatorElement_eq_one_iff_commute.1 ?_
    change ⁅PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (0 : Fin 2))),
      PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (1 : Fin 2)))⁆ = 1
    rw [← map_commutatorElement]
    exact (congrArg _ hw.symm).trans (PresentedGroup.one_of_mem rfl)
  let q : Multiplicative (Fin 2 → ℤ) →* SurfaceGroup 1 :=
    { toFun := fun a => u ^ a.toAdd 0 * v ^ a.toAdd 1
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add]
        exact Commute.mul_mul_mul_comm (huv.zpow_zpow (b.toAdd 0) (a.toAdd 1)) _ _ }
  have hqp : q.comp p = MonoidHom.id _ := by
    ext ⟨i, j⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases j <;> simp [p, q, f, u, v]
  have hpq : p.comp q = MonoidHom.id _ := by
    refine MonoidHom.ext fun a => Multiplicative.toAdd.injective (funext fun i => ?_)
    fin_cases i <;> simp [p, q, f, u, v]
  refine ⟨p.toMulEquiv q hqp hpq, fun w => ?_⟩
  show (p (surfaceVal 1 w)).toAdd = _
  induction w with
  | nil => funext i; simp [exponentSum]
  | cons a t ih =>
    rw [← List.singleton_append, surfaceVal_append, map_mul, toAdd_mul, ih]
    funext i
    have key : (p (surfaceVal 1 [a])).toAdd i = exponentSum i [a] := by
      obtain ⟨k, b⟩ := a
      by_cases hk : k < 2 * 1
      · obtain ⟨⟨x, j⟩, rfl⟩ := exists_letterIndex_eq hk
        obtain rfl : x = 0 := Subsingleton.elim _ _
        have hsingle : surfaceVal 1 [(letterIndex ((0 : Fin 1), j), b)] =
            bif b then PresentedGroup.of (0, j) else (PresentedGroup.of (0, j))⁻¹ := by
          cases b
          · rw [show [(letterIndex ((0 : Fin 1), j), false)] =
              FreeGroup.invRev [(letterIndex ((0 : Fin 1), j), true)] from rfl, surfaceVal_invRev,
              surfaceVal_single, cond_false]
          · rw [surfaceVal_single, cond_true]
        rw [hsingle]
        fin_cases j <;> fin_cases i <;> cases b <;> simp [p, f, exponentSum, letterIndex]
      · have h1 : surfaceVal 1 [(k, b)] = 1 := by
          rw [← surfaceVal_filter, List.filter_cons_of_neg (by simpa using hk), List.filter_nil,
            surfaceVal_nil]
        have hne : k ≠ (i : ℕ) := fun h => hk (by omega)
        simp [h1, exponentSum, hne]
    rw [Pi.add_apply, key]
    simp [exponentSum]

/-- The automorphisms of the group of the torus are the invertible matrices of exponent sums. -/
theorem exists_mulEquiv_torusMatrix :
    ∃ T : MulAut (SurfaceGroup 1) ≃* GL (Fin 2) ℤ, (∀ z, T (MulAut.conj z) = 1) ∧
      ∀ (φ : MulAut (SurfaceGroup 1)) (h : List GenWord), Represents h φ.toMonoidHom →
        entriesOf (T φ) = torusMatrix h := by
  obtain ⟨E, hE⟩ := exists_mulEquiv_exponentSum
  let L : MulAut (Multiplicative (Fin 2 → ℤ)) ≃* ((Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) :=
    { toFun := fun ψ => (AddEquiv.toMultiplicative.symm ψ).toIntLinearEquiv
      invFun := fun l => AddEquiv.toMultiplicative l.toAddEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let T := ((MulAut.congr E).trans L).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).symm.trans
      GeneralLinearGroup.toLin.symm)
  refine ⟨T, fun z => ?_, fun φ h hφ => ?_⟩
  · rw [show MulAut.conj z = 1 from MulEquiv.ext fun x => E.injective (by
      simp), map_one]
  have hT : ∀ v : Fin 2 → ℤ, (T φ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      (E (φ (E.symm (Multiplicative.ofAdd v)))).toAdd := fun v => by
    have := GeneralLinearGroup.toLin.apply_symm_apply
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).symm (L (MulAut.congr E φ)))
    exact congrArg (fun l : LinearMap.GeneralLinearGroup ℤ (Fin 2 → ℤ) =>
      (l : (Fin 2 → ℤ) →ₗ[ℤ] Fin 2 → ℤ) v) this
  have key : ∀ i j : Fin 2,
      (T φ : Matrix (Fin 2) (Fin 2) ℤ) i j = exponentSum i (h.getD j []) := fun i j => by
    have hgen : E.symm (Multiplicative.ofAdd (Pi.single j 1)) =
        PresentedGroup.of ((0 : Fin 1), j) := by
      refine E.symm_apply_eq.2 (Multiplicative.toAdd.injective ?_)
      rw [← surfaceVal_single, hE]
      funext i
      fin_cases i <;> fin_cases j <;> simp [exponentSum, letterIndex]
    have hcol := congrFun (hT (Pi.single j 1)) i
    rw [mulVec_single_one, hgen,
      show φ (PresentedGroup.of ((0 : Fin 1), j)) = _ from hφ (0, j), hE] at hcol
    simpa [letterIndex] using hcol
  simp [entriesOf, torusMatrix, key]

/-- The answer says whether the automorphisms are conjugate up to inner ones. -/
theorem torusAnswer_eq_true_iff {G : ℕ} (hG : G = 1) {φ ψ : MulAut (SurfaceGroup G)}
    {h h' : List GenWord} (hφ : Represents h φ.toMonoidHom) (hψ : Represents h' ψ.toMonoidHom) :
    torusAnswer h h' = true ↔ ∃ θ : MulAut (SurfaceGroup G), SameOuter (θ * φ * θ⁻¹) ψ := by
  subst hG
  obtain ⟨T, hconj, hT⟩ := exists_mulEquiv_torusMatrix
  rw [torusAnswer, ← hT φ h hφ, ← hT ψ h' hψ, torusConjTest_eq_true_iff, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨T.symm g, 1, T.injective (by simp [← hg])⟩
  · rintro ⟨θ, z, rfl⟩
    exact ⟨T θ, by simp [hconj]⟩

/-- **The answer of the torus is correct.** -/
theorem isConj_iff_torusAnswer {A : ℕ → GenWord → Bool} {c : ℕ × List (List ℕ)} {z : DoubleCert}
    (hA : IsWordTest A) (hc : IsListedSurface c) (hz : checksDouble A c z = true)
    {ef eg : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f g : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : PLEncoding.IsEncodingOf c ef f)
    (hg : PLEncoding.IsEncodingOf c eg g) (hG : z.1.1 = 1) (hrim : rimPairs c = []) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      torusAnswer ((doubleState c z ef).1.getD 0 []) ((doubleState c z eg).1.getD 0 []) = true := by
  simp only [checksDouble, Bool.and_eq_true] at hz
  obtain ⟨φ, ψ, hφ, hψ, hiff⟩ := exists_mulAut_isConj_closed hA hc hz.1 hrim hG.ge hf hg
  exact hiff.trans (torusAnswer_eq_true_iff hG hφ hψ).symm

end NormalSurfaces.Conjugacy
