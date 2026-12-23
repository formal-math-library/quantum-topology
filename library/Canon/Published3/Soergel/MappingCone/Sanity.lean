import Canon.Published3.Soergel.MappingCone
import Canon.Soergel.HomotopyData

/-!
# Tests for the mapping cone of complexes of graded bimodules

* The differential, and the maps `B → Cone(φ) → A[1]`.
* The cone of the identity is contractible, and a chain map whose cone is contractible is a
  homotopy equivalence.
* The cone of the multiplication by a variable on `R` is a resolution of the quotient.
-/

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {A B : BimoduleComplex k n}

/-- The differential of the mapping cone. -/
theorem mappingCone_d (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 0 φ)
    (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) (m : A.carrier × B.carrier) :
    (mappingCone φ hφ hd).d m = (-A.d m.1, φ m.1 + B.d m.2) := by
  refine Prod.ext ?_ rfl
  change (((-1 : ℤ).negOnePow : ℤ) : k) • A.d m.1 = -A.d m.1
  simp

/-- The inclusion of `B` in the mapping cone is a chain map that preserves both degrees. -/
theorem isHom_inr_mappingCone (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 0 φ)
    (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) :
    let ι : B.carrier →ₗ[k] (mappingCone φ hφ hd).carrier := LinearMap.inr k A.carrier B.carrier
    B.IsHom (mappingCone φ hφ hd) 0 ι ∧ ι ∘ₗ B.d = (mappingCone φ hφ hd).d ∘ₗ ι := by
  refine ⟨⟨fun j => ?_, fun j => ?_, fun a b m hm => ?_⟩, ?_⟩
  · exact LinearMap.ext fun m => Prod.ext (map_zero (A.xl j)).symm rfl
  · exact LinearMap.ext fun m => Prod.ext (map_zero (A.xr j)).symm rfl
  · rw [add_zero]
    exact ⟨zero_mem _, hm⟩
  · refine LinearMap.ext fun m => Eq.trans ?_ (mappingCone_d φ hφ hd (0, m)).symm
    change ((0 : A.carrier), B.d m) = (-A.d 0, φ 0 + B.d m)
    rw [map_zero, map_zero, neg_zero, zero_add]

/-- The projection of the mapping cone to `A[1]` is a chain map that preserves both degrees. -/
theorem isHom_fst_mappingCone (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 0 φ)
    (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) :
    let π : (mappingCone φ hφ hd).carrier →ₗ[k] (A.shift 0 (-1)).carrier :=
      LinearMap.fst k A.carrier B.carrier
    (mappingCone φ hφ hd).IsHom (A.shift 0 (-1)) 0 π ∧
      π ∘ₗ (mappingCone φ hφ hd).d = (A.shift 0 (-1)).d ∘ₗ π :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rw [add_zero]; exact hm.1⟩, rfl⟩

/-- The mapping cone of the identity is contractible. -/
theorem mappingCone_id :
    let C := mappingCone (A := A) (B := A) LinearMap.id
      ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rwa [add_zero]⟩ rfl
    ∃ h : C.carrier →ₗ[k] C.carrier, IsBimodHom C C 0 (-1) h ∧ ∀ m, C.d (h m) + h (C.d m) = m := by
  refine ⟨LinearMap.inl k A.carrier A.carrier ∘ₗ LinearMap.snd k A.carrier A.carrier,
    ⟨fun j m => Prod.ext rfl (map_zero (A.xl j)).symm,
      fun j m => Prod.ext rfl (map_zero (A.xr j)).symm, fun p q m hm => ⟨?_, zero_mem _⟩⟩,
    fun (m : A.carrier × A.carrier) => ?_⟩
  · have h : m.2 ∈ A.piece p q := hm.2
    rwa [show p = p + 0 - 0 by ring, show q = q + -1 - -1 by ring] at h
  · refine (congrArg₂ (· + ·) (mappingCone_d _ _ _ (m.2, 0))
      (congrArg _ (mappingCone_d _ _ _ m))).trans ?_
    change (-A.d m.2 + (m.1 + A.d m.2), m.2 + A.d 0 + 0) = m
    rw [map_zero, add_zero, add_zero, add_comm m.1, neg_add_cancel_left]

/-- A chain map whose mapping cone is contractible is a homotopy equivalence. -/
theorem exists_htpyData_of_mappingCone (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 0 φ)
    (hd : φ ∘ₗ A.d = B.d ∘ₗ φ)
    (h : (mappingCone φ hφ hd).carrier →ₗ[k] (mappingCone φ hφ hd).carrier)
    (hh : IsBimodHom (mappingCone φ hφ hd) (mappingCone φ hφ hd) 0 (-1) h)
    (hc : ∀ m, (mappingCone φ hφ hd).d (h m) + h ((mappingCone φ hφ hd).d m) = m) :
    ∃ H : HtpyData A B, H.f = φ := by
  let l : A.carrier × B.carrier →ₗ[k] A.carrier × B.carrier := h
  have hl (m : A.carrier × B.carrier) :
      ((-A.d (l m).1, φ (l m).1 + B.d (l m).2) + l (-A.d m.1, φ m.1 + B.d m.2) :
        A.carrier × B.carrier) = m :=
    (congrArg₂ (· + ·) (mappingCone_d φ hφ hd (h m))
      (congrArg h (mappingCone_d φ hφ hd m))).symm.trans (hc m)
  have hA (m : A.carrier) : l (-A.d m, φ m) = l (0, φ m) - l (A.d m, 0) := by
    rw [← map_sub]
    exact congrArg l (Prod.ext (zero_sub _).symm (sub_zero _).symm)
  have hB (m : B.carrier) : l (-A.d 0, φ 0 + B.d m) = l (0, B.d m) := by
    rw [map_zero, map_zero, neg_zero, zero_add]
  have hxl (j : Fin n) (m : A.carrier × B.carrier) :
      l (A.xl j m.1, B.xl j m.2) = (A.xl j (l m).1, B.xl j (l m).2) := hh.xl j m
  have hxr (j : Fin n) (m : A.carrier × B.carrier) :
      l (A.xr j m.1, B.xr j m.2) = (A.xr j (l m).1, B.xr j (l m).2) := hh.xr j m
  have hmem (p q : ℤ) (m : A.carrier × B.carrier) (h1 : m.1 ∈ A.piece p (q + 1))
      (h2 : m.2 ∈ B.piece p q) : (l m).1 ∈ A.piece p q ∧ (l m).2 ∈ B.piece p (q + -1) := by
    have h3 := hh.mem p q m ⟨by
      change m.1 ∈ A.piece (p - 0) (q - -1)
      rwa [sub_zero, sub_neg_eq_add], h2⟩
    have h4 : (l m).1 ∈ A.piece (p + 0 - 0) (q + -1 - -1) := h3.1
    have h5 : (l m).2 ∈ B.piece (p + 0) (q + -1) := h3.2
    rw [show p + 0 - 0 = p by ring, show q + -1 - -1 = q by ring] at h4
    rw [add_zero] at h5
    exact ⟨h4, h5⟩
  refine ⟨{
    f := φ
    g := LinearMap.fst k A.carrier B.carrier ∘ₗ l ∘ₗ LinearMap.inr k A.carrier B.carrier
    h := LinearMap.fst k A.carrier B.carrier ∘ₗ l ∘ₗ LinearMap.inl k A.carrier B.carrier
    h' := -(LinearMap.snd k A.carrier B.carrier ∘ₗ l ∘ₗ LinearMap.inr k A.carrier B.carrier)
    hf := ⟨fun j m => LinearMap.congr_fun (hφ.1 j) m, fun j m => LinearMap.congr_fun (hφ.2.1 j) m,
      fun p q m hm => by rw [add_zero]; exact hφ.2.2 p q m hm⟩
    hg := ⟨fun j m => ?_, fun j m => ?_, fun p q m hm => ?_⟩
    hh := ⟨fun j m => ?_, fun j m => ?_, fun p q m hm => ?_⟩
    hh' := ⟨fun j m => ?_, fun j m => ?_, fun p q m hm => ?_⟩
    f_d := fun m => LinearMap.congr_fun hd m
    g_d := fun m => ?_
    gf := fun m => ?_
    fg := fun m => ?_ }, rfl⟩
  · have := congrArg Prod.fst (hxl j (0, m))
    rwa [map_zero] at this
  · have := congrArg Prod.fst (hxr j (0, m))
    rwa [map_zero] at this
  · rw [add_zero, add_zero]
    exact (hmem p q (0, m) (zero_mem _) hm).1
  · have := congrArg Prod.fst (hxl j (m, 0))
    rwa [map_zero] at this
  · have := congrArg Prod.fst (hxr j (m, 0))
    rwa [map_zero] at this
  · rw [add_zero]
    exact (hmem p (q + -1) (m, 0) (by rwa [neg_add_cancel_right]) (zero_mem _)).1
  · have := congrArg (fun m => -Prod.snd m) (hxl j (0, m))
    rw [map_zero] at this
    exact this.trans (map_neg (B.xl j) _).symm
  · have := congrArg (fun m => -Prod.snd m) (hxr j (0, m))
    rw [map_zero] at this
    exact this.trans (map_neg (B.xr j) _).symm
  · rw [add_zero]
    exact neg_mem (hmem p q (0, m) (zero_mem _) hm).2
  · have := congrArg Prod.fst (hl (0, m))
    rw [hB] at this
    exact (neg_add_eq_zero.mp this).symm
  · have := congrArg Prod.fst (hl (m, 0))
    rw [map_zero, add_zero, hA] at this
    have h1 : -A.d (l (m, 0)).1 + ((l (0, φ m)).1 - (l (A.d m, 0)).1) = m := this
    change (l (0, φ m)).1 - m = A.d (l (m, 0)).1 + (l (A.d m, 0)).1
    rw [sub_eq_iff_eq_add]
    exact (by abel : (l (0, φ m)).1 = A.d (l (m, 0)).1 + (l (A.d m, 0)).1 +
      (-A.d (l (m, 0)).1 + ((l (0, φ m)).1 - (l (A.d m, 0)).1))).trans (congrArg (_ + ·) h1)
  · have := congrArg Prod.snd (hl (0, m))
    rw [hB] at this
    have h1 : φ (l (0, m)).1 + B.d (l (0, m)).2 + (l (0, B.d m)).2 = m := this
    change φ (l (0, m)).1 - m = B.d (-(l (0, m)).2) + -(l (0, B.d m)).2
    rw [map_neg, sub_eq_iff_eq_add]
    exact (by abel : φ (l (0, m)).1 = -B.d (l (0, m)).2 + -(l (0, B.d m)).2 +
      (φ (l (0, m)).1 + B.d (l (0, m)).2 + (l (0, B.d m)).2)).trans (congrArg (_ + ·) h1)

/-- The left multiplication by a variable is a chain map `M(-2) → M`. -/
theorem isHom_xl (M : BimoduleComplex k n) (i : Fin n) : (M.shift 2 0).IsHom M 0 (M.xl i) := by
  refine ⟨fun j => M.xl_comm i j, fun j => M.xl_xr_comm i j, fun a b m hm => ?_⟩
  have h := M.xl_mem i _ _ m hm
  rwa [sub_add_cancel, sub_zero, ← add_zero b] at h

theorem xl_comp_d (M : BimoduleComplex k n) (i : Fin n) :
    let f : (M.shift 2 0).carrier →ₗ[k] M.carrier := M.xl i
    f ∘ₗ (M.shift 2 0).d = M.d ∘ₗ f := by
  change M.xl i ∘ₗ ((((0 : ℤ).negOnePow : ℤ) : k) • M.d) = M.d ∘ₗ M.xl i
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, M.d_xl]

/-- The mapping cone of the multiplication by the variable `x i`, for a bimodule `M` in a single
homological degree on which `x i` is injective, has homology only in the second summand, where it is
`M` modulo the multiples of `x i`. -/
theorem mappingCone_xl (M : BimoduleComplex k n) (hM : M.d = 0) (i : Fin n)
    (hi : Function.Injective (M.xl i)) (m : M.carrier × M.carrier) :
    let C := mappingCone (A := M.shift 2 0) (M.xl i) (isHom_xl M i) (xl_comp_d M i)
    (C.d m = 0 ↔ m.1 = 0) ∧ ((∃ m', C.d m' = m) ↔ m.1 = 0 ∧ ∃ f, M.xl i f = m.2) := by
  intro C
  have hC (m : M.carrier × M.carrier) :
      C.d m = ((0, M.xl i m.1) : M.carrier × M.carrier) := by
    refine (mappingCone_d (A := M.shift 2 0) _ (isHom_xl M i) (xl_comp_d M i) m).trans ?_
    change (-((((0 : ℤ).negOnePow : ℤ) : k) • M.d m.1), M.xl i m.1 + M.d m.2) = _
    rw [hM, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, neg_zero, add_zero]
  refine ⟨⟨fun h => ?_, fun h => (hC m).trans (Prod.ext rfl ?_)⟩,
    fun ⟨m', h⟩ => ?_, fun ⟨h, f, hf⟩ => ⟨(f, 0), (hC (f, 0)).trans (Prod.ext h.symm hf)⟩⟩
  · exact hi ((congrArg Prod.snd ((hC m).symm.trans h)).trans (map_zero (M.xl i)).symm)
  · exact (congrArg (M.xl i) h).trans (map_zero _)
  · have h' := (hC m').symm.trans h
    exact ⟨(congrArg Prod.fst h').symm, m'.1, congrArg Prod.snd h'⟩

/-- In the mapping cone of the multiplication by `x i` on `R` the element `1` of the second summand
is a cycle and no boundary, so this cone is not contractible. -/
theorem mappingCone_xl_regular [Nontrivial k] (i : Fin n) :
    let R := regular k n
    let C := mappingCone (A := R.shift 2 0) (R.xl i) (isHom_xl R i) (xl_comp_d R i)
    let m : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k := (0, 1)
    C.d m = 0 ∧ ¬ ∃ m', C.d m' = m := by
  have hi : Function.Injective ((regular k n).xl i) := fun (f g : MvPolynomial (Fin n) k) h =>
    MvPolynomial.X_mul_cancel_left_iff.mp h
  have h := mappingCone_xl (regular k n) rfl i hi
    ((0 : MvPolynomial (Fin n) k), (1 : MvPolynomial (Fin n) k))
  refine ⟨h.1.mpr rfl, fun h' => ?_⟩
  obtain ⟨-, (f : MvPolynomial (Fin n) k), hf⟩ := h.2.mp h'
  have := congrArg (MvPolynomial.eval 0) (show MvPolynomial.X i * f = 1 from hf)
  simp at this

end Published3.Soergel
