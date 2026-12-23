/-
The weight spaces and the skew derivations of the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry
import Canon.Lemmas.QuantumGroup.HopfRelations
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap

/-!
# Weight spaces and skew derivations of the positive half

Let `U⁺` be the positive half of a quantum group: the algebra presented by generators `θ_i` and
the quantum Serre relations.

## Main definitions

* `Published3.QuantumGroup.PositiveHalf.weightSpace k q C ν`: the weight space `U⁺_ν`.
* `Published3.QuantumGroup.PositiveHalf.der k q C i`: the skew derivation `_i r` of `U⁺`.
* `Published3.QuantumGroup.PositiveHalf.derRight k q C i`: the skew derivation `r_i` of `U⁺`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup Matrix

/-- The quantum Serre relation between the matrices `(a x, s; 0, x)` and `(b y, t; 0, y)`: it holds
if it holds between `x` and `y`, and if one of `s` and `t` is `0` and the other is `0`, or `1` with
the right values of `a` and `b`. -/
theorem qSerre_triangular {k B : Type*} [Field k] [Ring B] [Algebra k B] (v : kˣ) (m : ℕ) {x y : B}
    (h : qSerre k v (m + 1) x y = 0) {a b : k} {s t : B} (hst : s = 0 ∨ t = 0)
    (hs : s = 0 ∨ s = 1 ∧ a = ((v ^ (2 : ℤ) : kˣ) : k) ∧ b = ((v ^ (-(m : ℤ)) : kˣ) : k))
    (ht : t = 0 ∨ t = 1 ∧ a = ((v ^ (-(m : ℤ)) : kˣ) : k)) :
    qSerre k v (m + 1) !![a • x, s; 0, x] !![b • y, t; 0, y] = 0 := by
  have e : ∀ (c : k) (z u : B), !![c • z, u; 0, z] =
      (!![c • z, 0; 0, z] : Matrix (Fin 2) (Fin 2) B) + !![0, u; 0, 0] := fun c z u => by simp
  have hD : qSerre k v (m + 1) (!![a • x, 0; 0, x] : Matrix (Fin 2) (Fin 2) B)
      !![b • y, 0; 0, y] = 0 := by
    have hd : ∀ (c : k) (z : B), (!![c • z, 0; 0, z] : Matrix (Fin 2) (Fin 2) B) =
        Matrix.diagonalAlgHom k ![c • z, z] := fun c z => by
      ext r l
      fin_cases r <;> fin_cases l <;> simp
    rw [hd, hd, ← map_qSerre]
    have h0 : qSerre k v (m + 1) ![a • x, x] ![b • y, y] = 0 := by
      funext r
      refine (map_qSerre (Pi.evalAlgHom k (fun _ : Fin 2 => B) r) v (m + 1) _ _).trans ?_
      fin_cases r
      · exact (qSerre_smul_smul v (m + 1) a b x y).trans (by rw [h, smul_zero]; rfl)
      · exact h
    rw [h0, map_zero]
  have hN : qSerre k v (m + 1) (!![0, s; 0, 0] : Matrix (Fin 2) (Fin 2) B) !![0, t; 0, 0] = 0 := by
    have h0 : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) B) = 0 := by
      ext r l
      fin_cases r <;> fin_cases l <;> rfl
    rcases hst with rfl | rfl
    · rw [h0, qSerre_zero_left _ (Nat.succ_ne_zero m)]
    · rw [h0]
      simp [qSerre]
  rw [e, e b, qSerre_add_add, hD, hN, add_zero]
  · rcases hs with rfl | ⟨rfl, ha, -⟩
    · simp
    · simp [ha]
  · rcases ht with rfl | ⟨rfl, ha⟩
    · simp
    · simp [ha]
  · ext r l
    rcases hs with rfl | ⟨rfl, -, hb⟩ <;> fin_cases r <;> fin_cases l <;> simp_all

variable {I : Type*} (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The weight space `U⁺_ν` of the positive half `U⁺` of a quantum group, for `ν = ∑ n_i α_i` with
natural numbers `n_i`: the span of the monomials `θ_{i₁} θ_{i₂} ⋯ θ_{iₘ}` with
`α_{i₁} + α_{i₂} + ⋯ + α_{iₘ} = ν`.

See more: balagovic-kolb-universal-k-matrix p.12
Convention: the weight space is the span of the monomials of weight `ν`; this is the source's space of common eigenvectors of the torus when `q` is no root of unity. -/
def weightSpace (ν : I →₀ ℕ) : Submodule k (PositiveHalf k q C) :=
  Submodule.span k {x | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧
    x = (w.map (theta k q C)).prod}

open Classical in
/-- The algebra map from `U⁺` to the `2 × 2` matrices over `U⁺` with
`θ_j ↦ (q ^ (α_i, α_j) θ_j, δ_ij; 0, θ_j)`.  It sends `x` of weight `μ` to
`(q ^ (α_i, μ) x, _i r (x); 0, x)`. -/
def derHom (i : I) : PositiveHalf k q C →ₐ[k] Matrix (Fin 2) (Fin 2) (PositiveHalf k q C) :=
  lift k q C (fun j => !![((q ^ C.pairing i j : kˣ) : k) • theta k q C j, if j = i then 1 else 0;
      0, theta k q C j]) fun a b hab => by
    obtain ⟨m, hm, hm'⟩ := Uq.serreExp_eq (C := C) hab
    rw [hm]
    refine qSerre_triangular _ m (hm ▸ qSerre_theta k q hab) ?_ ?_ ?_
    · by_cases ha : a = i
      · exact Or.inr (if_neg fun hb => hab (ha.trans hb.symm))
      · exact Or.inl (if_neg ha)
    · by_cases ha : a = i
      · subst ha
        refine Or.inr ⟨if_pos rfl, ?_, ?_⟩
        · rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
        · rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, hm', neg_neg]
      · exact Or.inl (if_neg ha)
    · by_cases hb : b = i
      · subst hb
        refine Or.inr ⟨if_pos rfl, ?_⟩
        rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, hm', neg_neg, C.symm]
      · exact Or.inl (if_neg hb)

/-- Lusztig's skew derivation `_i r` of the positive half `U⁺` of a quantum group: the linear map
with `_i r (θ_j) = δ_ij` and `_i r (x y) = _i r (x) y + q ^ (α_i, μ) x _i r (y)` for `x` of weight
`μ`.

See more: balagovic-kolb-universal-k-matrix p.13 -/
def der (i : I) : PositiveHalf k q C →ₗ[k] PositiveHalf k q C :=
  Matrix.entryLinearMap k (PositiveHalf k q C) 0 1 ∘ₗ (derHom k q C i).toLinearMap

/-- The antiautomorphism `σ` as a linear map. -/
def sigmaLinear : PositiveHalf k q C →ₗ[k] PositiveHalf k q C :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (sigma k q C).toLinearMap

/-- Lusztig's skew derivation `r_i` of the positive half `U⁺` of a quantum group: the linear map
with `r_i (θ_j) = δ_ij` and `r_i (x y) = q ^ (α_i, ν) r_i (x) y + x r_i (y)` for `y` of weight `ν`.
It is the map `σ ∘ _i r ∘ σ`, for the antiautomorphism `σ` of `U⁺` that fixes the generators.

See more: balagovic-kolb-universal-k-matrix p.13
See more: balagovic-kolb-universal-k-matrix p.14 -/
def derRight (i : I) : PositiveHalf k q C →ₗ[k] PositiveHalf k q C :=
  sigmaLinear k q C ∘ₗ der k q C i ∘ₗ sigmaLinear k q C

end Published3.QuantumGroup.PositiveHalf

end
