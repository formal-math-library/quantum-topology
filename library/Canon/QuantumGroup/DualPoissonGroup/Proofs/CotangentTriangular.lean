/-
The triangular parts of the isomorphism with the cotangent space of the l-centre.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Translations

/-!
# Tangent functionals and the triangular decomposition

The isomorphism of `𝔤` with the cotangent space of `Z₀` at the identity preserves degrees, so it
sends `𝔫₋`, `𝔥` and `𝔫₊` to the spans of the classes of the `y`, the torus and the `x`
coordinates.  Dually, the tangent functionals of `𝔫₊` and `𝔫₋` are the combinations of the
`y` and of the `x` coordinates, and that of `2η`, `η ∈ 𝔥`, is minus the degree evaluated at `η`.

## Main results

* `Uq.cotangentEquiv_of_mem_pos`, `Uq.cotangentEquiv_of_mem_neg`,
  `Uq.cotangentEquiv_of_mem_cartan`: the three parts.
* `Uq.exists_posBasis`, `Uq.exists_negBasis`: the bases dual to the coordinates.
* `Uq.exists_cartanWeight`: the functionals of `𝔥`.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent Finsupp

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {l : ℕ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : ℂ) l) {w : List I} (hw : C.IsLongestWord w)

/-- The isomorphism preserves degrees. -/
theorem cotangentEquiv_weight {γ : I →₀ ℤ} {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ C.rootSpace γ) (ν : I →₀ ℤ) :
    linBracket hC hl hodd hd hζ hw (cotangentEquiv hC hl hodd hd hζ hw z) (torusVector ℂ w ν) =
      torusEigenvalue ℂ C ζ l γ ν • cotangentEquiv hC hl hodd hd hζ hw z := by
  induction ν using Finsupp.induction_linear with
  | zero =>
    have h : torusVector ℂ w (0 : I →₀ ℤ) = 0 := by ext <;> simp [torusVector]
    simp [h, torusEigenvalue]
  | add f g hf hg =>
    have h : torusVector ℂ w (f + g) = torusVector ℂ w f + torusVector ℂ w g := by
      ext <;> simp [torusVector]
    rw [h, map_add, hf, hg, ← add_smul]
    simp [torusEigenvalue, mul_add, add_mul, add_comm]
  | single i m =>
    obtain ⟨r, b, -, -, -, -, hH⟩ := exists_cotangentEquiv_gen hC hl hodd hd hζ hw i
    have h := congrArg (cotangentEquiv hC hl hodd hd hζ hw) (C.lie_serreH_of_mem hz i)
    rw [cotangentEquiv_lie, hH, map_smul, LinearMap.smul_apply,
      linBracket_swap hC hl hodd hd hζ hw _ (torusVector ℂ w _), map_smul] at h
    have hm : torusVector ℂ w (single i m) = (m : ℂ) • torusVector ℂ w (single i 1) := by
      ext j <;> simp [torusVector, Finsupp.single_apply]
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hd0 : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    have h' := congrArg (fun t => (-(m : ℂ) * ((l : ℂ) * l * C.d i / (ζ : ℂ))) • t) h
    simp only [smul_smul, smul_neg] at h'
    rw [hm, map_smul, torusEigenvalue, C.latticeForm_single_right, Units.val_inv_eq_inv_val]
    refine Eq.trans ?_ (h'.trans (congrArg (fun t : ℂ => t • _) ?_))
    · rw [← neg_smul]
      congr 1
      have := ζ.ne_zero
      field_simp
    · push_cast
      ring

/-- The coordinates of an element of degree `γ` in the other degrees vanish. -/
theorem cotangentEquiv_coord_eq_zero {γ : I →₀ ℤ} {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ C.rootSpace γ) :
    (∀ r, -C.wordRoot w r ≠ γ → (cotangentEquiv hC hl hodd hd hζ hw z).1 r = 0) ∧
      (γ ≠ 0 → (cotangentEquiv hC hl hodd hd hζ hw z).2.1 = 0) ∧
        ∀ r, C.wordRoot w r ≠ γ → (cotangentEquiv hC hl hodd hd hζ hw z).2.2 r = 0 := by
  set u := cotangentEquiv hC hl hodd hd hζ hw z
  have hu : ∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector ℂ w ν) =
      torusEigenvalue ℂ C ζ l γ ν • u := cotangentEquiv_weight hC hl hodd hd hζ hw hz
  simp only [linBracket_torusVector, Prod.ext_iff, funext_iff, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
  have key : ∀ (δ : I →₀ ℤ) (c : ℂ), δ ≠ γ →
      (∀ ν, torusEigenvalue ℂ C ζ l δ ν * c = torusEigenvalue ℂ C ζ l γ ν * c) → c = 0 := by
    intro δ c hne hc
    obtain ⟨ν, hν⟩ := exists_latticeForm_ne_zero C hw (sub_ne_zero.2 hne)
    have h := hc ν
    rw [← sub_eq_zero, ← sub_mul] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [map_sub, AddMonoidHom.sub_apply] at hν
    simp only [torusEigenvalue, ← sub_mul, ← neg_sub', mul_ne_zero_iff]
    refine ⟨neg_ne_zero.2 ?_, Units.ne_zero _⟩
    rw [← Int.cast_sub, Int.cast_ne_zero, ← mul_sub]
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) hν
  refine ⟨fun r hr => key _ _ hr fun ν => ?_, fun hγ => funext fun i => ?_,
    fun r hr => key _ _ hr fun ν => ?_⟩
  · exact (hu ν).1 r
  · refine key 0 _ hγ.symm fun ν => ?_
    rw [← (hu ν).2.1 i]
    simp [torusEigenvalue]
  · exact (hu ν).2.2 r

omit [Fintype I] [DecidableEq I] in
include hw in
/-- The roots of the word are positive. -/
theorem wordRoot_pos (r : Fin w.length) : (0 : I →₀ ℤ) < C.wordRoot w r :=
  lt_of_le_of_ne (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) (C.wordRoot_ne_zero w r).symm

/-- **`𝔫₊` has only `x` coordinates.** -/
theorem cotangentEquiv_of_mem_pos {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ CartanMatrix.posNilradical C.cartan) :
    (cotangentEquiv hC hl hodd hd hζ hw z).1 = 0 ∧
      (cotangentEquiv hC hl hodd hd hζ hw z).2.1 = 0 := by
  have h := C.posNilradical_le_iSup hC hz
  clear hz
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem γ z hz =>
    obtain ⟨h1, h2, -⟩ := cotangentEquiv_coord_eq_zero hC hl hodd hd hζ hw hz
    exact ⟨funext fun r => h1 r ((neg_neg_of_pos (wordRoot_pos hw r)).trans γ.2).ne,
      h2 γ.2.ne'⟩
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]

/-- **`𝔫₋` has only `y` coordinates.** -/
theorem cotangentEquiv_of_mem_neg {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ CartanMatrix.negNilradical C.cartan) :
    (cotangentEquiv hC hl hodd hd hζ hw z).2.1 = 0 ∧
      (cotangentEquiv hC hl hodd hd hζ hw z).2.2 = 0 := by
  have h := C.negNilradical_le_iSup hC hz
  clear hz
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem γ z hz =>
    obtain ⟨-, h2, h3⟩ := cotangentEquiv_coord_eq_zero hC hl hodd hd hζ hw hz
    exact ⟨h2 γ.2.ne, funext fun r => h3 r (γ.2.trans (wordRoot_pos hw r)).ne'⟩
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]

/-- **`𝔥` has only torus coordinates.** -/
theorem cotangentEquiv_of_mem_cartan {z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : z ∈ CartanMatrix.cartanSpan C.cartan) :
    (cotangentEquiv hC hl hodd hd hζ hw z).1 = 0 ∧
      (cotangentEquiv hC hl hodd hd hζ hw z).2.2 = 0 := by
  rw [C.cartanSpan_eq] at hz
  obtain ⟨h1, -, h3⟩ := cotangentEquiv_coord_eq_zero hC hl hodd hd hζ hw hz
  exact ⟨funext fun r => h1 r (neg_neg_of_pos (wordRoot_pos hw r)).ne,
    funext fun r => h3 r (wordRoot_pos hw r).ne'⟩

/-- The tangent functional of an element of `𝔫₊` only sees the `y` coordinates. -/
theorem tangentFunctional_pos_eq_zero {X : Matrix.ToLieAlgebra ℂ C.cartan}
    (hX : X ∈ CartanMatrix.posNilradical C.cartan)
    {u : (Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)} (hu : u.1 = 0) :
    tangentFunctional hC hl hodd hd hζ hw X u = 0 := by
  obtain ⟨z, rfl⟩ := (cotangentEquiv hC hl hodd hd hζ hw).surjective u
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular z
  have hm0 : m = 0 := by
    refine (cotangentEquiv hC hl hodd hd hζ hw).map_eq_zero_iff.1 (Prod.ext ?_ (Prod.ext
      (cotangentEquiv_of_mem_neg hC hl hodd hd hζ hw hm).1
      (cotangentEquiv_of_mem_neg hC hl hodd hd hζ hw hm).2))
    rw [map_add, map_add, Prod.fst_add, Prod.fst_add,
      (cotangentEquiv_of_mem_pos hC hl hodd hd hζ hw hp).1,
      (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh).1, zero_add, zero_add] at hu
    exact hu
  rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply, hm0, add_zero, map_add,
    C.invariantForm_pos_pos hC hX hp, C.invariantForm_pos_cartan hC hX hh, add_zero, mul_zero]

/-- The tangent functional of an element of `𝔫₋` only sees the `x` coordinates. -/
theorem tangentFunctional_neg_eq_zero {Y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hY : Y ∈ CartanMatrix.negNilradical C.cartan)
    {u : (Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)} (hu : u.2.2 = 0) :
    tangentFunctional hC hl hodd hd hζ hw Y u = 0 := by
  obtain ⟨z, rfl⟩ := (cotangentEquiv hC hl hodd hd hζ hw).surjective u
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular z
  have hp0 : p = 0 := by
    refine (cotangentEquiv hC hl hodd hd hζ hw).map_eq_zero_iff.1 (Prod.ext
      (cotangentEquiv_of_mem_pos hC hl hodd hd hζ hw hp).1 (Prod.ext
      (cotangentEquiv_of_mem_pos hC hl hodd hd hζ hw hp).2 ?_))
    rw [map_add, map_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add,
      (cotangentEquiv_of_mem_neg hC hl hodd hd hζ hw hm).2,
      (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh).2, add_zero, add_zero] at hu
    exact hu
  rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply, hp0, zero_add, map_add,
    C.invariantForm_neg_neg hC hY hm, C.invariantForm_neg_cartan hC hY hh, add_zero, mul_zero]

/-- A functional of `y` coordinates comes from `𝔫₊`, one of `x` coordinates from `𝔫₋`. -/
theorem mem_of_tangentFunctional_eq_zero {d : Matrix.ToLieAlgebra ℂ C.cartan} :
    ((∀ u, u.1 = 0 → tangentFunctional hC hl hodd hd hζ hw d u = 0) →
        d ∈ CartanMatrix.posNilradical C.cartan) ∧
      ((∀ u, u.2.2 = 0 → tangentFunctional hC hl hodd hd hζ hw d u = 0) →
        d ∈ CartanMatrix.negNilradical C.cartan) := by
  have hc : -((ζ : ℂ) / (2 * l * l)) ≠ 0 := by
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [this, ζ.ne_zero]
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular d
  have hB : ∀ x, tangentFunctional hC hl hodd hd hζ hw (p + h + m)
      (cotangentEquiv hC hl hodd hd hζ hw x) = 0 → C.invariantForm hC (p + h + m) x = 0 := by
    intro x hx
    rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply] at hx
    exact (mul_eq_zero.1 hx).resolve_left hc
  have hsplit : ∀ p' ∈ CartanMatrix.posNilradical C.cartan,
      ∀ h' ∈ CartanMatrix.cartanSpan C.cartan, ∀ m' ∈ CartanMatrix.negNilradical C.cartan,
      C.invariantForm hC (p + h + m) p' = C.invariantForm hC m p' ∧
      C.invariantForm hC (p + h + m) h' = C.invariantForm hC h h' ∧
      C.invariantForm hC (p + h + m) m' = C.invariantForm hC p m' := by
    intro p' hp' h' hh' m' hm'
    simp only [map_add, LinearMap.add_apply, C.invariantForm_pos_pos hC hp hp',
      C.invariantForm_pos_cartan hC hp hh', C.invariantForm_neg_neg hC hm hm',
      C.invariantForm_neg_cartan hC hm hh', C.invariantForm_comm hC h p',
      C.invariantForm_pos_cartan hC hp' hh, C.invariantForm_comm hC h m',
      C.invariantForm_neg_cartan hC hm' hh, add_zero, zero_add, and_self]
  have hz : (∀ h' ∈ CartanMatrix.cartanSpan C.cartan, C.invariantForm hC (p + h + m) h' = 0) →
      h = 0 := fun H => C.eq_zero_of_invariantForm hC fun y => by
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
    rw [map_add, map_add, C.invariantForm_comm hC h p', C.invariantForm_pos_cartan hC hp' hh,
      C.invariantForm_comm hC h m', C.invariantForm_neg_cartan hC hm' hh,
      ← (hsplit p' hp' h' hh' m' hm').2.1, H h' hh', add_zero, add_zero]
  constructor
  · intro H
    have hh0 : h = 0 := hz fun h' hh' =>
      hB h' (H _ (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh').1)
    have hm0 : m = 0 := C.eq_zero_of_invariantForm hC fun y => by
      obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
      rw [map_add, map_add, C.invariantForm_neg_cartan hC hm hh',
        C.invariantForm_neg_neg hC hm hm', ← (hsplit p' hp' h' hh' m' hm').1,
        hB p' (H _ (cotangentEquiv_of_mem_pos hC hl hodd hd hζ hw hp').1), add_zero, add_zero]
    simpa [hh0, hm0] using hp
  · intro H
    have hh0 : h = 0 := hz fun h' hh' =>
      hB h' (H _ (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh').2)
    have hp0 : p = 0 := C.eq_zero_of_invariantForm hC fun y => by
      obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := C.exists_triangular y
      rw [map_add, map_add, C.invariantForm_pos_cartan hC hp hh',
        C.invariantForm_pos_pos hC hp hp', ← (hsplit p' hp' h' hh' m' hm').2.2,
        hB m' (H _ (cotangentEquiv_of_mem_neg hC hl hodd hd hζ hw hm').2), zero_add, zero_add]
    simpa [hh0, hp0] using hm

omit [Fintype I] [DecidableEq I] in
/-- A vector minus the part of its `y` coordinates, and minus that of its `x` coordinates. -/
theorem exists_eq_sum_add (u : (Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)) :
    (∃ v, v.1 = 0 ∧ u = ∑ r, u.1 r • rootVec ℂ w (.inr r) + v) ∧
      ∃ v, v.2.2 = 0 ∧ u = ∑ r, u.2.2 r • rootVec ℂ w (.inl r) + v := by
  refine ⟨⟨(0, u.2.1, u.2.2), rfl, ?_⟩, ⟨(u.1, u.2.1, 0), rfl, ?_⟩⟩ <;>
    · simp only [rootVec_inl, rootVec_inr]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- **The basis of `𝔫₊` dual to the `y` coordinates.** -/
theorem exists_posBasis :
    ∃ b : Module.Basis (Fin w.length) ℂ (CartanMatrix.posNilradical C.cartan),
      ∀ i u, tangentFunctional hC hl hodd hd hζ hw (b i : Matrix.ToLieAlgebra ℂ C.cartan) u =
        u.1 i := by
  let φ : CartanMatrix.posNilradical C.cartan →ₗ[ℂ] Fin w.length → ℂ :=
    LinearMap.pi fun r => (LinearMap.applyₗ (rootVec ℂ w (.inr r))) ∘ₗ
      tangentFunctional hC hl hodd hd hζ hw ∘ₗ
        (CartanMatrix.posNilradical C.cartan).toSubmodule.subtype
  have hval : ∀ (X : CartanMatrix.posNilradical C.cartan) u,
      tangentFunctional hC hl hodd hd hζ hw (X : Matrix.ToLieAlgebra ℂ C.cartan) u =
        ∑ r, u.1 r * φ X r := by
    intro X u
    obtain ⟨⟨v, hv, e⟩, -⟩ := exists_eq_sum_add u
    conv_lhs => rw [e]
    rw [map_add, tangentFunctional_pos_eq_zero hC hl hodd hd hζ hw X.2 hv, add_zero, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul]; rfl
  have hinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun X hX => Subtype.ext ?_)
    refine C.eq_zero_of_invariantForm hC fun y => ?_
    have h := hval X (cotangentEquiv hC hl hodd hd hζ hw y)
    rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply, hX] at h
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa [this, ζ.ne_zero] using h
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨d, hd'⟩ := tangentFunctional_surjective hC hl hodd hd hζ hw
      (∑ r, c r • (LinearMap.proj r ∘ₗ LinearMap.fst ℂ _ _))
    have hmem : d ∈ CartanMatrix.posNilradical C.cartan :=
      (mem_of_tangentFunctional_eq_zero hC hl hodd hd hζ hw).1 fun u hu => by simp [hd', hu]
    refine ⟨⟨d, hmem⟩, funext fun r => ?_⟩
    show tangentFunctional hC hl hodd hd hζ hw d (rootVec ℂ w (.inr r)) = c r
    simp [hd', rootVec_inr, Pi.single_apply]
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩), fun i u => ?_⟩
  rw [hval, Module.Basis.coe_ofEquivFun]
  have e : φ ((LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm (Pi.single i 1)) = Pi.single i 1 :=
    (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  simp [e, Pi.single_apply]

/-- **The basis of `𝔫₋` dual to minus the `x` coordinates.** -/
theorem exists_negBasis :
    ∃ b : Module.Basis (Fin w.length) ℂ (CartanMatrix.negNilradical C.cartan),
      ∀ i u, tangentFunctional hC hl hodd hd hζ hw (-(b i : Matrix.ToLieAlgebra ℂ C.cartan)) u =
        u.2.2 i := by
  let φ : CartanMatrix.negNilradical C.cartan →ₗ[ℂ] Fin w.length → ℂ :=
    -(LinearMap.pi fun r => (LinearMap.applyₗ (rootVec ℂ w (.inl r))) ∘ₗ
      tangentFunctional hC hl hodd hd hζ hw ∘ₗ
        (CartanMatrix.negNilradical C.cartan).toSubmodule.subtype)
  have hval : ∀ (Y : CartanMatrix.negNilradical C.cartan) u,
      tangentFunctional hC hl hodd hd hζ hw (-(Y : Matrix.ToLieAlgebra ℂ C.cartan)) u =
        ∑ r, u.2.2 r * φ Y r := by
    intro Y u
    obtain ⟨-, v, hv, e⟩ := exists_eq_sum_add u
    conv_lhs => rw [e]
    rw [map_neg, map_add, LinearMap.neg_apply, LinearMap.neg_apply,
      tangentFunctional_neg_eq_zero hC hl hodd hd hζ hw Y.2 hv, neg_zero, add_zero, map_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul]; simp [φ]; exact Or.inl rfl
  have hinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun Y hY => Subtype.ext ?_)
    refine C.eq_zero_of_invariantForm hC fun y => ?_
    have h := hval Y (cotangentEquiv hC hl hodd hd hζ hw y)
    rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply, hY] at h
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa [this, ζ.ne_zero] using h
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨d, hd'⟩ := tangentFunctional_surjective hC hl hodd hd hζ hw
      (∑ r, c r • (LinearMap.proj r ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))
    have hmem : d ∈ CartanMatrix.negNilradical C.cartan :=
      (mem_of_tangentFunctional_eq_zero hC hl hodd hd hζ hw).2 fun u hu => by simp [hd', hu]
    refine ⟨-⟨d, hmem⟩, funext fun r => ?_⟩
    show -tangentFunctional hC hl hodd hd hζ hw (-d) (rootVec ℂ w (.inl r)) = c r
    simp [hd', rootVec_inl, Pi.single_apply]
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩), fun i u => ?_⟩
  rw [hval, Module.Basis.coe_ofEquivFun]
  have e : φ ((LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm (Pi.single i 1)) = Pi.single i 1 :=
    (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  simp [e, Pi.single_apply]

/-- **The degrees at an element of `𝔥` and its tangent functional.** -/
theorem exists_cartanWeight {η : Matrix.ToLieAlgebra ℂ C.cartan}
    (hη : η ∈ CartanMatrix.cartanSpan C.cartan) :
    ∃ c : (I →₀ ℤ) →+ ℂ, (∀ ν, ∀ z ∈ C.rootSpace ν, ⁅η, z⁆ = c ν • z) ∧
      (∀ u, tangentFunctional hC hl hodd hd hζ hw ((2 : ℂ) • η) u =
        -∑ i, u.2.1 i * c (single i 1)) ∧
      ∀ μ, tangentFunctional hC hl hodd hd hζ hw ((2 : ℂ) • η) (torusVector ℂ w μ) = -c μ := by
  let c : (I →₀ ℤ) →+ ℂ := Finsupp.liftAddHom fun i =>
    (AddMonoidHom.mulRight ((C.d i : ℂ) *
      C.invariantForm hC (CartanMatrix.serreH C.cartan i) η)).comp (Int.castAddHom ℂ)
  have hc : ∀ i, c (single i 1) =
      (C.d i : ℂ) * C.invariantForm hC (CartanMatrix.serreH C.cartan i) η := fun i => by
    simp [c]
  have hval : ∀ u, tangentFunctional hC hl hodd hd hζ hw ((2 : ℂ) • η) u =
      -∑ i, u.2.1 i * c (single i 1) := by
    intro u
    have hu := eq_sum_rootVec (k := ℂ) (w := w) u
    have hη' : ∀ v, v.2.1 = 0 → tangentFunctional hC hl hodd hd hζ hw ((2 : ℂ) • η) v = 0 := by
      intro v hv
      obtain ⟨z, rfl⟩ := (cotangentEquiv hC hl hodd hd hζ hw).surjective v
      obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := C.exists_triangular z
      have hh0 : h = 0 := by
        refine (cotangentEquiv hC hl hodd hd hζ hw).map_eq_zero_iff.1 (Prod.ext
          (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh).1 (Prod.ext ?_
          (cotangentEquiv_of_mem_cartan hC hl hodd hd hζ hw hh).2))
        rw [map_add, map_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, Prod.fst_add,
          (cotangentEquiv_of_mem_pos hC hl hodd hd hζ hw hp).2,
          (cotangentEquiv_of_mem_neg hC hl hodd hd hζ hw hm).1, zero_add, add_zero] at hv
        exact hv
      rw [tangentFunctional_apply, LinearEquiv.symm_apply_apply, hh0, add_zero, map_smul,
        LinearMap.smul_apply, map_add, C.invariantForm_comm hC η,
        C.invariantForm_pos_cartan hC hp hη, C.invariantForm_comm hC η,
        C.invariantForm_neg_cartan hC hm hη, add_zero, smul_zero, mul_zero]
    conv_lhs => rw [hu]
    rw [map_add, map_add,
      hη' (∑ r, u.1 r • rootVec ℂ w (.inr r)) (by simp [rootVec_inr, Prod.snd_sum]),
      hη' (∑ r, u.2.2 r • rootVec ℂ w (.inl r)) (by simp [rootVec_inl, Prod.fst_sum, Prod.snd_sum]),
      zero_add, add_zero, map_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, b, -, -, -, -, hH⟩ := exists_cotangentEquiv_gen hC hl hodd hd hζ hw i
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hd0 : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    have hT : (cotangentEquiv hC hl hodd hd hζ hw).symm (torusVector ℂ w (single i 1)) =
        ((l : ℂ) * l * C.d i / (ζ : ℂ)) • CartanMatrix.serreH C.cartan i := by
      rw [LinearEquiv.symm_apply_eq, map_smul, hH, smul_smul]
      have := ζ.ne_zero
      field_simp
      simp
    rw [map_smul, tangentFunctional_apply, hT, map_smul, map_smul, LinearMap.smul_apply, hc,
      C.invariantForm_comm hC η, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have := ζ.ne_zero
    field_simp
  refine ⟨c, fun ν z hz => ?_, hval, fun μ => ?_⟩
  · have hlin : ∀ a ∈ CartanMatrix.cartanSpan C.cartan, ⁅a, z⁆ = (ν.sum fun i n =>
        (n : ℂ) * ((C.d i : ℂ) *
          C.invariantForm hC (CartanMatrix.serreH C.cartan i) a)) • z := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, rfl⟩ := hb
        rw [C.lie_serreH_of_mem hz j]
        congr 1
        clear hz
        induction ν using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg =>
          rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), map_add,
            Int.cast_add, hf, hg]
        | single i n =>
          rw [Finsupp.sum_single_index (by simp), C.simpleCoroot_single, C.invariantForm_H_H]
          have hj : (C.d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
          have hd' : (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := by
            exact_mod_cast C.symm i j
          push_cast
          field_simp
          linear_combination -(n : ℂ) * hd'
      | zero => simp
      | add a b _ _ ha hb =>
        rw [add_lie, ha, hb, ← add_smul]
        simp [mul_add, Finsupp.sum_add]
      | smul t a _ ha =>
        rw [smul_lie, ha, smul_smul]
        simp [Finsupp.mul_sum, mul_left_comm]
    rw [hlin η hη]
    congr 1
  · rw [hval]
    conv_rhs => rw [← Finsupp.univ_sum_single μ, map_sum]
    simp [torusVector, c]

end Uq

end QuantumGroup
