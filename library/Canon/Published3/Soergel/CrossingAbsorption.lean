/-
The Rouquier complex of a crossing, tensored with the bimodule of the same crossing, is that
bimodule up to a shift.
-/
import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.Crossing

/-!
# The bimodule `B_i` absorbs a crossing
-/

open scoped TensorProduct

noncomputable section

namespace Published3

open Soergel Soergel.BimoduleComplex

namespace CrossingAbsorption

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The element `f ⊗ g` of the bimodule `B_i`, as a bilinear map. -/
def soergelMk : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] (soergel k n i).carrier :=
  LinearMap.mk₂ k (fun f g => f ⊗ₜ[invariants k n i] g) TensorProduct.add_tmul
    (fun c f g => (TensorProduct.smul_tmul' c f g).symm) TensorProduct.tmul_add
    fun c f g => TensorProduct.tmul_smul c f g

/-- A bilinear map on two copies of the polynomial ring in which the polynomials invariant under the
`i`-th transposition can be moved from one argument to the other, as a linear map on `B_i`. -/
def soergelLift {V : Type*} [AddCommGroup V] [Module k V]
    (F : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hF : ∀ s ∈ invariants k n i, ∀ f g, F (s * f) g = F f (s * g)) :
    (soergel k n i).carrier →ₗ[k] V where
  toFun := TensorProduct.liftAddHom (R := invariants k n i)
    (LinearMap.toAddMonoidHom'.comp F.toAddMonoidHom) fun s f g => hF s s.2 f g
  map_add' := map_add _
  map_smul' c (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) := by
    change TensorProduct.liftAddHom _ _ (c • t) = c • TensorProduct.liftAddHom _ _ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => exact LinearMap.congr_fun (map_smul F c f) g
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable {k n i}

/-- The map induced by a balanced bilinear map, on `f ⊗ g`. -/
@[simp]
theorem soergelLift_mk {V : Type*} [AddCommGroup V] [Module k V]
    (F : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hF : ∀ s ∈ invariants k n i, ∀ f g, F (s * f) g = F f (s * g)) (f g : MvPolynomial (Fin n) k) :
    soergelLift k n i F hF (soergelMk k n i f g) = F f g :=
  rfl

/-- A property of the elements `f ⊗ g` that passes to sums holds on all of `B_i`. -/
theorem soergel_induction {motive : (soergel k n i).carrier → Prop}
    (mk : ∀ f g, motive (soergelMk k n i f g))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (t : (soergel k n i).carrier) :
    motive t := by
  refine TensorProduct.induction_on (R := invariants k n i) (motive := motive) t ?_ mk add
  have := mk 0 0
  rwa [map_zero] at this

/-- The left action of a variable on `f ⊗ g`. -/
@[simp]
theorem xl_soergelMk (j : Fin n) (f g : MvPolynomial (Fin n) k) :
    (soergel k n i).xl j (soergelMk k n i f g) = soergelMk k n i (MvPolynomial.X j * f) g := by
  change (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * (f ⊗ₜ[invariants k n i] g) =
    (MvPolynomial.X j * f) ⊗ₜ[invariants k n i] g
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The right action of a variable on `f ⊗ g`. -/
@[simp]
theorem xr_soergelMk (j : Fin n) (f g : MvPolynomial (Fin n) k) :
    (soergel k n i).xr j (soergelMk k n i f g) = soergelMk k n i f (MvPolynomial.X j * g) := by
  change (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * (f ⊗ₜ[invariants k n i] g) =
    f ⊗ₜ[invariants k n i] (MvPolynomial.X j * g)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- An invariant polynomial passes through the tensor product. -/
theorem soergelMk_mul_left {s : MvPolynomial (Fin n) k} (hs : s ∈ invariants k n i)
    (f g : MvPolynomial (Fin n) k) : soergelMk k n i (s * f) g = soergelMk k n i f (s * g) :=
  TensorProduct.smul_tmul (R := invariants k n i) (⟨s, hs⟩ : invariants k n i) f g

/-- A polynomial between two factors of a tensor product of copies of `B_i` can be moved from one to
the other. -/
theorem tmul_soergelMk_mul (M : BimoduleComplex k n) (s f g : MvPolynomial (Fin n) k)
    (m : M.carrier) : tmul (soergel k n i) M (soergelMk k n i f (s * g)) m =
      tmul (soergel k n i) M (soergelMk k n i f g) (M.lact s m) := by
  induction s using MvPolynomial.induction_on generalizing g m with
  | C c => rw [← MvPolynomial.smul_eq_C_mul, map_smul, lact_C, smul_tmul, tmul_smul]
  | add p q hp hq =>
    rw [add_mul, map_add, map_add, add_tmul, hp, hq, LinearMap.add_apply, tmul_add]
  | mul_X p j hp =>
    rw [mul_assoc, hp, ← xr_soergelMk, xr_tmul, mul_comm p, lact_X_mul]

/-- The left action of a polynomial on `f ⊗ g`. -/
theorem lact_soergelMk (s f g : MvPolynomial (Fin n) k) :
    (soergel k n i).lact s (soergelMk k n i f g) = soergelMk k n i (s * f) g := by
  induction s using MvPolynomial.induction_on generalizing f with
  | C c => rw [lact_C, ← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply]
  | add p q hp hq =>
    rw [map_add, add_mul, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | mul_X p j hp => rw [lact_mul_X, xl_soergelMk, hp, mul_assoc]

/-- The degree of `f ⊗ g` is one less than the sum of the degrees of `f` and `g`. -/
theorem soergelMk_mem {a p q : ℤ} {f g : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n p)
    (hg : g ∈ polyPiece k n q) (h : p + q = a + 1) :
    soergelMk k n i f g ∈ (soergel k n i).piece a 0 := by
  change soergelMk k n i f g ∈ if (0 : ℤ) = 0 then soergelPiece k n i (a + 1) else ⊥
  rw [if_pos rfl]
  exact Submodule.subset_span ⟨p, f, g, hf, by rwa [show a + 1 - p = q by omega], rfl⟩

/-- Induction on the homogeneous elements of one bidegree of `B_i`. -/
theorem soergel_piece_induction {a b : ℤ} {motive : (soergel k n i).carrier → Prop}
    (mk : ∀ p q f g, f ∈ polyPiece k n p → g ∈ polyPiece k n q → p + q = a + 1 → b = 0 →
      motive (soergelMk k n i f g))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x)) {t : (soergel k n i).carrier}
    (ht : t ∈ (soergel k n i).piece a b) : motive t := by
  change t ∈ if b = 0 then soergelPiece k n i (a + 1) else ⊥ at ht
  by_cases hb : b = 0
  · rw [if_pos hb] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
      exact mk p _ f g hf hg (by omega) hb
    | zero => exact zero
    | add x y _ _ hx hy => exact add x y hx hy
    | smul c x _ hx => exact smul c x hx
  · rw [if_neg hb] at ht
    rwa [show t = 0 from ht]

variable (k n i)

/-- The contraction `f ⊗ g ↦ ∂(f) g` of `B_i`, for the Demazure operator `∂` of the `i`-th
transposition. -/
def contraction : (soergel k n i).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  soergelLift k n i
    (LinearMap.mul k (MvPolynomial (Fin n) k) ∘ₗ demazure (lo n i) (hi n i)) fun s hs f g => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul_apply',
        demazure_invariant_mul (lo_ne_hi n i) ((mem_invariants k n i s).1 hs)]
      ring

/-- The contraction on `f ⊗ g`. -/
theorem contraction_mk (f g : MvPolynomial (Fin n) k) :
    contraction k n i (soergelMk k n i f g) = demazure (lo n i) (hi n i) f * g :=
  rfl

/-- The map `f ⊗ g ↦ (g' ⊗ h ↦ f ⊗ ∂(g g') h)`. -/
def mergeAux :
    (soergel k n i).carrier →ₗ[k] (soergel k n i).carrier →ₗ[k] (soergel k n i).carrier :=
  soergelLift k n i
    (LinearMap.mk₂ k (fun f g => soergelMk k n i f ∘ₗ contraction k n i ∘ₗ (soergel k n i).lact g)
      (fun f f' g => by rw [map_add, LinearMap.add_comp])
      (fun c f g => by rw [map_smul, LinearMap.smul_comp])
      (fun f g g' => by rw [map_add, LinearMap.comp_add, LinearMap.comp_add])
      fun c f g => by rw [map_smul, LinearMap.comp_smul, LinearMap.comp_smul]) <| by
    intro s hs f g
    refine LinearMap.ext fun b => ?_
    induction b using soergel_induction with
    | mk g' h =>
      simp only [LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, lact_soergelMk,
        contraction_mk]
      rw [soergelMk_mul_left hs, mul_assoc,
        demazure_invariant_mul (lo_ne_hi n i) ((mem_invariants k n i s).1 hs), mul_assoc]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The map `mergeAux` on `f ⊗ g`. -/
theorem mergeAux_mk (f g : MvPolynomial (Fin n) k) (b : (soergel k n i).carrier) :
    mergeAux k n i (soergelMk k n i f g) b =
      soergelMk k n i f (contraction k n i ((soergel k n i).lact g b)) :=
  rfl

/-- The projection `(f ⊗ g) ⊗ (g' ⊗ h) ↦ f ⊗ ∂(g g') h` of `B_i ⊗ B_i` to `B_i`. -/
def mergeMap : ((soergel k n i).tensor (soergel k n i)).carrier →ₗ[k] (soergel k n i).carrier :=
  tensorLift _ _ (mergeAux k n i) fun j b b' => by
    induction b using soergel_induction with
    | mk f g => rw [xr_soergelMk, mergeAux_mk, mergeAux_mk, mul_comm, lact_mul_X]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The projection of `B_i ⊗ B_i` to `B_i` on pure tensors. -/
theorem mergeMap_tmul (f g g' h : MvPolynomial (Fin n) k) :
    mergeMap k n i (tmul _ _ (soergelMk k n i f g) (soergelMk k n i g' h)) =
      soergelMk k n i f (demazure (lo n i) (hi n i) (g * g') * h) := by
  rw [mergeMap, tensorLift_tmul, mergeAux_mk, lact_soergelMk, contraction_mk]

/-- The map `f ⊗ h ↦ (f ⊗ 1) ⊗ (1 ⊗ h)` of `B_i` to `B_i ⊗ B_i`. -/
def splitMap : (soergel k n i).carrier →ₗ[k] ((soergel k n i).tensor (soergel k n i)).carrier :=
  soergelLift k n i
    ((tmulₗ (soergel k n i) (soergel k n i)).compl₁₂ ((soergelMk k n i).flip 1)
      (soergelMk k n i 1)) fun s hs f g => by
    change tmul _ _ (soergelMk k n i (s * f) 1) (soergelMk k n i 1 g) =
      tmul _ _ (soergelMk k n i f 1) (soergelMk k n i 1 (s * g))
    rw [soergelMk_mul_left hs, tmul_soergelMk_mul, lact_soergelMk, soergelMk_mul_left hs]

/-- The splitting on `f ⊗ h`. -/
theorem splitMap_mk (f h : MvPolynomial (Fin n) k) :
    splitMap k n i (soergelMk k n i f h) =
      tmul _ _ (soergelMk k n i f 1) (soergelMk k n i 1 h) :=
  rfl

/-- The map `m ↦ m x - x m` is a map of bimodules of bidegree `(2, 0)`. -/
theorem isBimodHom_xr_sub_xl (M : BimoduleComplex k n) (j : Fin n) :
    IsBimodHom M M 2 0 (M.xr j - M.xl j) where
  xl l m := by
    simp only [LinearMap.sub_apply, map_sub, M.xl_xr_comm_apply l j, M.xl_comm_apply l j]
  xr l m := by
    simp only [LinearMap.sub_apply, map_sub, M.xr_comm_apply l j, M.xl_xr_comm_apply j l]
  mem p q m hm := by
    rw [add_zero]
    exact sub_mem (M.xr_mem j p q m hm) (M.xl_mem j p q m hm)

/-- The inclusion `f ⊗ h ↦ (f ⊗ x - x f ⊗ 1) ⊗ (1 ⊗ h)` of `B_i` in `B_i ⊗ B_i`, where `x` is the
variable of the lower strand. -/
def inclusionMap : (soergel k n i).carrier →ₗ[k] ((soergel k n i).tensor (soergel k n i)).carrier :=
  tensorMap ((soergel k n i).xr (lo n i) - (soergel k n i).xl (lo n i)) LinearMap.id
    (isBimodHom_xr_sub_xl k n (soergel k n i) (lo n i)).xr (fun _ _ => rfl) ∘ₗ splitMap k n i

/-- The inclusion on `f ⊗ h`. -/
theorem inclusionMap_mk (f h : MvPolynomial (Fin n) k) :
    inclusionMap k n i (soergelMk k n i f h) =
      tmul _ _ (soergelMk k n i f (MvPolynomial.X (lo n i)) -
        soergelMk k n i (MvPolynomial.X (lo n i) * f) 1) (soergelMk k n i 1 h) := by
  rw [inclusionMap, LinearMap.comp_apply, splitMap_mk, tensorMap_tmul, LinearMap.sub_apply,
    xr_soergelMk, xl_soergelMk, mul_one]
  rfl

/-- The projection of `B_i ⊗ B_i` to `B_i` undoes the inclusion. -/
theorem mergeMap_inclusionMap (b : (soergel k n i).carrier) :
    mergeMap k n i (inclusionMap k n i b) = b := by
  induction b using soergel_induction with
  | mk f h =>
    rw [inclusionMap_mk, sub_tmul, map_sub, mergeMap_tmul, mergeMap_tmul, mul_one, mul_one,
      demazure_X_left (lo_ne_hi n i), demazure_one (lo_ne_hi n i), zero_mul, map_zero, one_mul,
      sub_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The projection of `B_i ⊗ B_i` to `B_i` is a map of bimodules of bidegree `(-1, 0)`. -/
theorem isBimodHom_mergeMap :
    IsBimodHom ((soergel k n i).tensor (soergel k n i)) (soergel k n i) (-1) 0
      (mergeMap k n i) where
  xl j t := by
    induction t using tensor_induction with
    | tmul b b' =>
      induction b using soergel_induction with
      | mk f g =>
        induction b' using soergel_induction with
        | mk g' h => rw [tensor_xl_tmul, xl_soergelMk, mergeMap_tmul, mergeMap_tmul, xl_soergelMk]
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  xr j t := by
    induction t using tensor_induction with
    | tmul b b' =>
      induction b using soergel_induction with
      | mk f g =>
        induction b' using soergel_induction with
        | mk g' h =>
          rw [tensor_xr_tmul, xr_soergelMk, mergeMap_tmul, mergeMap_tmul, xr_soergelMk,
            mul_left_comm]
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  mem p q t ht := by
    refine tensor_piece_induction _ _
      (motive := fun t => mergeMap k n i t ∈ (soergel k n i).piece (p + -1) (q + 0))
      ?_ ?_ ?_ ?_ t ht
    · intro p' q' b b' hb hb'
      refine soergel_piece_induction (motive := fun b => mergeMap k n i (tmul _ _ b b') ∈
        (soergel k n i).piece (p + -1) (q + 0)) ?_ ?_ ?_ ?_ hb
      · intro r s f g hf hg hrs hq'
        refine soergel_piece_induction (motive := fun b' => mergeMap k n i
          (tmul _ _ (soergelMk k n i f g) b') ∈
            (soergel k n i).piece (p + -1) (q + 0)) ?_ ?_ ?_ ?_ hb'
        · intro r' s' g' h hg' hh hrs' hq
          rw [mergeMap_tmul, show q + 0 = 0 by omega]
          refine soergelMk_mem hf (mul_mem_polyPiece k n _ _ _ _
            (Soergel.Crossing.demazure_mem_polyPiece k n (lo_ne_hi n i)
              (mul_mem_polyPiece k n _ _ _ _ hg hg')) hh) ?_
          omega
        · rw [tmul_zero, map_zero]; exact zero_mem _
        · intro x y hx hy; rw [tmul_add, map_add]; exact add_mem hx hy
        · intro c x hx; rw [tmul_smul, map_smul]; exact Submodule.smul_mem _ c hx
      · rw [zero_tmul, map_zero]; exact zero_mem _
      · intro x y hx hy; rw [add_tmul, map_add]; exact add_mem hx hy
      · intro c x hx; rw [smul_tmul, map_smul]; exact Submodule.smul_mem _ c hx
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The splitting is a map of bimodules of bidegree `(-1, 0)`. -/
theorem isBimodHom_splitMap :
    IsBimodHom (soergel k n i) ((soergel k n i).tensor (soergel k n i)) (-1) 0
      (splitMap k n i) where
  xl j b := by
    induction b using soergel_induction with
    | mk f h => rw [xl_soergelMk, splitMap_mk, splitMap_mk, tensor_xl_tmul, xl_soergelMk]
    | add x y hx hy => simp only [map_add, hx, hy]
  xr j b := by
    induction b using soergel_induction with
    | mk f h => rw [xr_soergelMk, splitMap_mk, splitMap_mk, tensor_xr_tmul, xr_soergelMk]
    | add x y hx hy => simp only [map_add, hx, hy]
  mem p q b hb := by
    refine soergel_piece_induction (motive := fun b => splitMap k n i b ∈
      ((soergel k n i).tensor (soergel k n i)).piece (p + -1) (q + 0)) ?_ ?_ ?_ ?_ hb
    · intro r s f g hf hg hrs hq
      rw [splitMap_mk, hq]
      have h1 : (1 : MvPolynomial (Fin n) k) ∈ polyPiece k n 0 := one_mem_polyPiece k n
      have := tmul_mem_piece _ _ (soergelMk_mem (i := i) (a := r - 1) hf h1 (by omega))
        (soergelMk_mem (i := i) (a := s - 1) h1 hg (by omega))
      rwa [show r - 1 + (s - 1) = p + -1 by omega] at this
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The inclusion of `B_i` in `B_i ⊗ B_i` is a map of bimodules of bidegree `(1, 0)`. -/
theorem isBimodHom_inclusionMap :
    IsBimodHom (soergel k n i) ((soergel k n i).tensor (soergel k n i)) 1 0
      (inclusionMap k n i) :=
  (((isBimodHom_xr_sub_xl k n (soergel k n i) (lo n i)).tensorMap
    (IsBimodHom.id (soergel k n i))).comp (isBimodHom_splitMap k n i)).congr_deg rfl rfl

/-- Multiplication in the first factor: `(f ⊗ g) ⊗ b ↦ f g ⊗ b` from `B_i ⊗ M` to `R ⊗ M`. -/
def firstMul (M : BimoduleComplex k n) :
    ((soergel k n i).tensor M).carrier →ₗ[k] ((regular k n).tensor M).carrier :=
  tensorMap (mulMap k n i) LinearMap.id (fun j => LinearMap.congr_fun (mulMap_comp_xr k n i j))
    (fun _ _ => rfl)

/-- Multiplication in the first factor, on pure tensors. -/
theorem firstMul_tmul (M : BimoduleComplex k n) (f g : MvPolynomial (Fin n) k) (m : M.carrier) :
    firstMul k n i M (tmul _ _ (soergelMk k n i f g) m) =
      tmul (regular k n) M (ofPoly (f * g)) m := by
  exact congrArg (fun p : (regular k n).carrier => tmul (regular k n) M p m) (mulMap_tmul k n i f g)

/-- The product in the first factor undoes the splitting. -/
theorem firstMul_splitMap (b : (soergel k n i).carrier) :
    firstMul k n i (soergel k n i) (splitMap k n i b) = tmul (regular k n) _ (ofPoly 1) b := by
  induction b using soergel_induction with
  | mk f h =>
    rw [splitMap_mk, firstMul_tmul, regular_tmul, lact_soergelMk, mul_one, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]

/-- Multiplication in the first factor vanishes on the image of the inclusion. -/
theorem firstMul_inclusionMap (b : (soergel k n i).carrier) :
    firstMul k n i (soergel k n i) (inclusionMap k n i b) = 0 := by
  induction b using soergel_induction with
  | mk f h =>
    rw [inclusionMap_mk, sub_tmul, map_sub, firstMul_tmul, firstMul_tmul, mul_one, mul_comm f,
      sub_self]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- An element of `B_i ⊗ B_i` is the sum of its two components. -/
theorem inclusionMap_mergeMap_add (t : ((soergel k n i).tensor (soergel k n i)).carrier) :
    inclusionMap k n i (mergeMap k n i t) +
      splitMap k n i (leftUnitInv _ (firstMul k n i (soergel k n i) t)) = t := by
  induction t using tensor_induction with
  | tmul b b' =>
    induction b using soergel_induction with
    | mk f g =>
      induction b' using soergel_induction with
      | mk g' h =>
        have hd : demazure (lo n i) (hi n i) (g * g') ∈ invariants k n i :=
          (mem_invariants k n i _).2 (rename_swap_demazure (lo_ne_hi n i) _)
        have hq : g * g' - demazure (lo n i) (hi n i) (g * g') * MvPolynomial.X (lo n i) ∈
            invariants k n i :=
          (mem_invariants k n i _).2 (rename_swap_sub_demazure_mul_X (lo_ne_hi n i) _)
        rw [mergeMap_tmul, inclusionMap_mk, firstMul_tmul, leftUnitInv_tmul, lact_soergelMk,
          sub_tmul]
        generalize demazure (lo n i) (hi n i) (g * g') = d at hd hq ⊢
        generalize (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) = x at hq ⊢
        have h1 : soergelMk k n i (g * g') h =
            soergelMk k n i 1 ((g * g' - d * x) * h) + soergelMk k n i x (d * h) := by
          rw [← soergelMk_mul_left hq, ← soergelMk_mul_left hd, ← LinearMap.add_apply, ← map_add,
            mul_one, sub_add_cancel]
        have h2 : soergelMk k n i (f * g * g') h =
            soergelMk k n i f ((g * g' - d * x) * h) + soergelMk k n i (x * f) (d * h) := by
          rw [← soergelMk_mul_left hq, ← soergelMk_mul_left hd, ← LinearMap.add_apply, ← map_add]
          congr 2
          ring
        have h3 (s m : MvPolynomial (Fin n) k) : tmul _ _ (soergelMk k n i f s)
            (soergelMk k n i 1 m) = tmul _ _ (soergelMk k n i f 1) (soergelMk k n i s m) := by
          rw [← mul_one s, tmul_soergelMk_mul, lact_soergelMk]
        have h4 : tmul _ _ (soergelMk k n i f g) (soergelMk k n i g' h) =
            tmul _ _ (soergelMk k n i f 1) (soergelMk k n i (g * g') h) := by
          rw [← lact_soergelMk, ← tmul_soergelMk_mul, mul_one]
        rw [h4, h1, h2, map_add, splitMap_mk, splitMap_mk, tmul_add, h3 x]
        abel
      | add x y hx hy => simp only [tmul_add, map_add]; rw [add_add_add_comm, hx, hy]
    | add x y hx hy => simp only [add_tmul, map_add]; rw [add_add_add_comm, hx, hy]
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]

/-- The term `B_i` of the complex `B_i → R(1)`. -/
def fromBimodule : (soergel k n i).carrier →ₗ[k] (positiveEH k n i).carrier :=
  LinearMap.inl k (soergel k n i).carrier (regular k n).carrier

/-- The term `R(1)` of the complex `B_i → R(1)`. -/
def fromRing : (regular k n).carrier →ₗ[k] (positiveEH k n i).carrier :=
  LinearMap.inr k (soergel k n i).carrier (regular k n).carrier

/-- The projection of the complex `B_i → R(1)` to its term `B_i`. -/
def toBimodule : (positiveEH k n i).carrier →ₗ[k] (soergel k n i).carrier :=
  LinearMap.fst k (soergel k n i).carrier (regular k n).carrier

/-- The projection of the complex `B_i → R(1)` to its term `R(1)`. -/
def toRing : (positiveEH k n i).carrier →ₗ[k] (regular k n).carrier :=
  LinearMap.snd k (soergel k n i).carrier (regular k n).carrier

/-- The inclusion of the term `B_i` has bidegree `(0, 0)`. -/
theorem isBimodHom_fromBimodule :
    IsBimodHom (soergel k n i) (positiveEH k n i) 0 0 (fromBimodule k n i) :=
  isBimodHom_coneInl _ _ _ _ _

/-- The inclusion of the term `R(1)`, as a map from `R`, has bidegree `(-1, 1)`. -/
theorem isBimodHom_fromRing :
    IsBimodHom (regular k n) (positiveEH k n i) (-1) 1 (fromRing k n i) :=
  ((isBimodHom_coneInr (soergel k n i) ((regular k n).shift (-1) 1) _ _ _).comp
    (isBimodHom_unshift_symm (regular k n) (-1) 1)).congr_deg rfl rfl

/-- The projection to the term `B_i` has bidegree `(0, 0)`. -/
theorem isBimodHom_toBimodule :
    IsBimodHom (positiveEH k n i) (soergel k n i) 0 0 (toBimodule k n i) :=
  isBimodHom_coneFst _ _ _ _ _

/-- The projection to the term `R(1)`, as a map to `R`, has bidegree `(1, -1)`. -/
theorem isBimodHom_toRing :
    IsBimodHom (positiveEH k n i) (regular k n) 1 (-1) (toRing k n i) :=
  ((isBimodHom_unshift (regular k n) (-1) 1).comp
    (isBimodHom_coneSnd (soergel k n i) ((regular k n).shift (-1) 1) _ _ _)).congr_deg rfl rfl

/-- The differential of `B_i → R(1)` is the multiplication. -/
theorem positiveEH_d_apply (m : (positiveEH k n i).carrier) :
    (positiveEH k n i).d m = fromRing k n i (mulMap k n i (toBimodule k n i m)) := by
  refine Prod.ext rfl ?_
  change mulMap k n i m.1 +
    (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) = mulMap k n i m.1
  rw [smul_zero, add_zero]

/-- A map on the first factor of a tensor product, the other factor being `B_i`. -/
def onFirst {M M' : BimoduleComplex k n} {a b : ℤ} (f : M.carrier →ₗ[k] M'.carrier)
    (hf : IsBimodHom M M' a b f) :
    (M.tensor (soergel k n i)).carrier →ₗ[k] (M'.tensor (soergel k n i)).carrier :=
  tensorMap f LinearMap.id hf.xr fun _ _ => rfl

/-- A map on the first factor, on pure tensors. -/
theorem onFirst_tmul {M M' : BimoduleComplex k n} {a b : ℤ} (f : M.carrier →ₗ[k] M'.carrier)
    (hf : IsBimodHom M M' a b f) (m : M.carrier) (b' : (soergel k n i).carrier) :
    onFirst k n i f hf (tmul _ _ m b') = tmul _ _ (f m) b' :=
  rfl

/-- A map on the first factor has the same bidegree as the given one. -/
theorem isBimodHom_onFirst {M M' : BimoduleComplex k n} {a b : ℤ} (f : M.carrier →ₗ[k] M'.carrier)
    (hf : IsBimodHom M M' a b f) :
    IsBimodHom (M.tensor (soergel k n i)) (M'.tensor (soergel k n i)) a b (onFirst k n i f hf) :=
  (hf.tensorMap (IsBimodHom.id (soergel k n i))).congr_deg (add_zero a) (add_zero b)

/-- The differential of `(B_i → R(1)) ⊗ B_i`. -/
theorem tensor_d_eq (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    ((positiveEH k n i).tensor (soergel k n i)).d t =
      onFirst k n i _ (isBimodHom_fromRing k n i) (firstMul k n i _
        (onFirst k n i _ (isBimodHom_toBimodule k n i) t)) := by
  induction t using tensor_induction with
  | tmul m b =>
    rw [tensor_d_tmul, positiveEH_d_apply, onFirst_tmul]
    rw [show (soergel k n i).d b = 0 from rfl, tmul_zero, add_zero]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection to `B_i ⊗ B_i` undoes the inclusion. -/
theorem toBimodule_fromBimodule (t : ((soergel k n i).tensor (soergel k n i)).carrier) :
    onFirst k n i _ (isBimodHom_toBimodule k n i)
      (onFirst k n i _ (isBimodHom_fromBimodule k n i) t) = t := by
  induction t using tensor_induction with
  | tmul m b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection to `B_i ⊗ B_i` vanishes on `R(1) ⊗ B_i`. -/
theorem toBimodule_fromRing (t : ((regular k n).tensor (soergel k n i)).carrier) :
    onFirst k n i _ (isBimodHom_toBimodule k n i)
      (onFirst k n i _ (isBimodHom_fromRing k n i) t) = 0 := by
  induction t using tensor_induction with
  | tmul m b => exact zero_tmul _ _ b
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The projection to `R(1) ⊗ B_i` undoes the inclusion. -/
theorem toRing_fromRing (t : ((regular k n).tensor (soergel k n i)).carrier) :
    onFirst k n i _ (isBimodHom_toRing k n i)
      (onFirst k n i _ (isBimodHom_fromRing k n i) t) = t := by
  induction t using tensor_induction with
  | tmul m b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An element of `(B_i → R(1)) ⊗ B_i` is the sum of its two components. -/
theorem fromBimodule_add_fromRing (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    onFirst k n i _ (isBimodHom_fromBimodule k n i)
        (onFirst k n i _ (isBimodHom_toBimodule k n i) t) +
      onFirst k n i _ (isBimodHom_fromRing k n i)
        (onFirst k n i _ (isBimodHom_toRing k n i) t) = t := by
  induction t using tensor_induction with
  | tmul m b =>
    simp only [onFirst_tmul]
    rw [← add_tmul]
    congr 1
    exact Prod.ext (add_zero m.1) (zero_add m.2)
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]

/-- The differential of `B_i(-1)` is zero. -/
theorem shift_soergel_d (b : ((soergel k n i).shift 1 0).carrier) :
    ((soergel k n i).shift 1 0).d b = 0 :=
  LinearMap.congr_fun (shift_d_eq_zero (soergel k n i) 1 0 rfl) b

/-- The projection of `(B_i → R(1)) ⊗ B_i` to `B_i`. -/
def absorbMap : ((positiveEH k n i).tensor (soergel k n i)).carrier →ₗ[k] (soergel k n i).carrier :=
  mergeMap k n i ∘ₗ onFirst k n i _ (isBimodHom_toBimodule k n i)

/-- The inclusion of `B_i` in `(B_i → R(1)) ⊗ B_i`. -/
def emitMap : (soergel k n i).carrier →ₗ[k] ((positiveEH k n i).tensor (soergel k n i)).carrier :=
  onFirst k n i _ (isBimodHom_fromBimodule k n i) ∘ₗ inclusionMap k n i

/-- The projection to `B_i` is a chain map. -/
theorem absorbMap_d (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    absorbMap k n i (((positiveEH k n i).tensor (soergel k n i)).d t) = 0 := by
  rw [absorbMap, LinearMap.comp_apply, tensor_d_eq, toBimodule_fromRing, map_zero]

/-- The inclusion of `B_i` is a chain map. -/
theorem d_emitMap (b : (soergel k n i).carrier) :
    ((positiveEH k n i).tensor (soergel k n i)).d (emitMap k n i b) = 0 := by
  rw [tensor_d_eq, emitMap, LinearMap.comp_apply, toBimodule_fromBimodule, firstMul_inclusionMap,
    map_zero]

/-- The projection to `B_i` undoes the inclusion. -/
theorem absorbMap_emitMap (b : (soergel k n i).carrier) :
    absorbMap k n i (emitMap k n i b) = b := by
  rw [absorbMap, emitMap, LinearMap.comp_apply, LinearMap.comp_apply, toBimodule_fromBimodule,
    mergeMap_inclusionMap]

/-- The map `(b, p) ⊗ b' ↦ (p b' ⊗ 1, 0)`, which cancels `R(1) ⊗ B_i` against the summand `B_i(1)`
of `B_i ⊗ B_i`. -/
def cancelMap : ((positiveEH k n i).tensor (soergel k n i)).carrier →ₗ[k]
    ((positiveEH k n i).tensor (soergel k n i)).carrier :=
  onFirst k n i _ (isBimodHom_fromBimodule k n i) ∘ₗ splitMap k n i ∘ₗ
    leftUnitInv (soergel k n i) ∘ₗ onFirst k n i _ (isBimodHom_toRing k n i)

/-- The differential after the map `cancelMap` is the projection to `R(1) ⊗ B_i`. -/
theorem d_cancelMap (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    ((positiveEH k n i).tensor (soergel k n i)).d (cancelMap k n i t) =
      onFirst k n i _ (isBimodHom_fromRing k n i)
        (onFirst k n i _ (isBimodHom_toRing k n i) t) := by
  rw [tensor_d_eq, cancelMap, LinearMap.comp_apply, toBimodule_fromBimodule, LinearMap.comp_apply,
    firstMul_splitMap, LinearMap.comp_apply]
  exact congrArg _ ((leftUnitEquiv (soergel k n i)).apply_symm_apply _)

/-- The map `cancelMap` after the differential is the projection to the summand `B_i(1)`. -/
theorem cancelMap_d (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    cancelMap k n i (((positiveEH k n i).tensor (soergel k n i)).d t) =
      onFirst k n i _ (isBimodHom_fromBimodule k n i) (splitMap k n i
        (leftUnitInv _ (firstMul k n i _ (onFirst k n i _ (isBimodHom_toBimodule k n i) t)))) := by
  rw [tensor_d_eq, cancelMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    toRing_fromRing]

/-- The two composites of `cancelMap` with the differential are what the retraction to `B_i` leaves
out. -/
theorem emitMap_absorbMap (t : ((positiveEH k n i).tensor (soergel k n i)).carrier) :
    emitMap k n i (absorbMap k n i t) + (((positiveEH k n i).tensor (soergel k n i)).d
      (cancelMap k n i t) + cancelMap k n i (((positiveEH k n i).tensor (soergel k n i)).d t)) =
        t := by
  rw [d_cancelMap, cancelMap_d, emitMap, absorbMap, LinearMap.comp_apply, LinearMap.comp_apply,
    add_comm (onFirst k n i _ (isBimodHom_fromRing k n i) _), ← add_assoc, ← map_add,
    inclusionMap_mergeMap_add, fromBimodule_add_fromRing]

end CrossingAbsorption

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

open CrossingAbsorption in
/-- The complex `B_i → R(1)` of a positive crossing, tensored with the bimodule `B_i`, is homotopy
equivalent to `B_i(-1)`: of the two summands `B_i(1)` and `B_i(-1)` of `B_i ⊗ B_i` the first is
cancelled by the term `R(1) ⊗ B_i`.

See more: jensen-2-braid-group p.22 -/
def crossingAbsorption :
    HtpyData ((positiveEH k n i).tensor (soergel k n i)) ((soergel k n i).shift 1 0) where
  f := (unshift (soergel k n i) 1 0).symm.toLinearMap ∘ₗ absorbMap k n i
  g := emitMap k n i ∘ₗ (unshift (soergel k n i) 1 0).toLinearMap
  h := -cancelMap k n i
  h' := 0
  hf := ((isBimodHom_unshift_symm _ 1 0).comp ((isBimodHom_mergeMap k n i).comp
    (isBimodHom_onFirst k n i _ (isBimodHom_toBimodule k n i)))).congr_deg rfl rfl
  hg := ((isBimodHom_onFirst k n i _ (isBimodHom_fromBimodule k n i)).comp
    ((isBimodHom_inclusionMap k n i).comp (isBimodHom_unshift _ 1 0))).congr_deg rfl rfl
  hh := (((isBimodHom_onFirst k n i _ (isBimodHom_fromBimodule k n i)).comp
    ((isBimodHom_splitMap k n i).comp ((IsBimodHom.symm _ (leftUnitEquiv_isBimodHom _)).comp
      (isBimodHom_onFirst k n i _ (isBimodHom_toRing k n i))))).congr_deg rfl rfl).neg
  hh' := IsBimodHom.zero _ _ 0 (-1)
  f_d t := by rw [shift_soergel_d, LinearMap.comp_apply, absorbMap_d, map_zero]
  g_d b := by rw [shift_soergel_d, map_zero, LinearMap.comp_apply, d_emitMap]
  gf t := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq (emitMap_absorbMap k n i t))
  fg b := by
    rw [shift_soergel_d, zero_add, LinearMap.zero_apply, sub_eq_zero]
    exact absorbMap_emitMap k n i b

end Published3
