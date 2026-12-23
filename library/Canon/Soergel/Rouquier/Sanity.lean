import Canon.Soergel.Rouquier
import Canon.Lemmas.Soergel.Tensor
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.CochainComplex
import Canon.Lemmas.Soergel.FullTwistTwo
import Canon.Lemmas.Soergel.MarkovHM
import Canon.Lemmas.Soergel.TwoStrandTorus

/-!
# Tests for cones and Rouquier complexes
-/

namespace Soergel

namespace RouquierSanity

section

open TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### The complex `(A → B)` -/

/-- The differential of `(A → B)` is `(x, y) ↦ (d x, f x + d y)`. -/
theorem cone_d_apply (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (x : A.carrier) (y : B.carrier) :
    (BimoduleComplex.cone A B f hf hd).d (x, y) = (A.d x, f x + B.d y) :=
  rfl

/-- `B` is a subcomplex of `(A → B)`. -/
theorem cone_d_inr (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (y : B.carrier) :
    (BimoduleComplex.cone A B f hf hd).d (0, y) = (0, B.d y) := by
  change (A.d 0, f 0 + B.d y) = (0, B.d y)
  rw [map_zero, map_zero, zero_add]

/-- The bidegree `(a, b)` part of `(A → B)` consists of the pairs of elements of bidegree
`(a, b)`. -/
theorem mem_cone_piece (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (a b : ℤ) (x : A.carrier)
    (y : B.carrier) :
    (x, y) ∈ (BimoduleComplex.cone A B f hf hd).piece a b ↔ x ∈ A.piece a b ∧ y ∈ B.piece a b :=
  Iff.rfl

/-- The variables act on `(A → B)` componentwise. -/
theorem cone_xl_apply (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (i : Fin n) (x : A.carrier)
    (y : B.carrier) :
    (BimoduleComplex.cone A B f hf hd).xl i (x, y) = (A.xl i x, B.xl i y) :=
  rfl

/-- The variables act on `(A → B)` componentwise. -/
theorem cone_xr_apply (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (i : Fin n) (x : A.carrier)
    (y : B.carrier) :
    (BimoduleComplex.cone A B f hf hd).xr i (x, y) = (A.xr i x, B.xr i y) :=
  rfl

/-- The differential of `(A → B)` is the differential of the direct sum exactly when the map
vanishes. -/
theorem cone_d_eq_prodMap_iff (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) :
    (∀ x y, (BimoduleComplex.cone A B f hf hd).d (x, y) = (A.d x, B.d y)) ↔ f = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have h1 := h x 0
    change (A.d x, f x + B.d 0) = (A.d x, B.d 0) at h1
    rw [map_zero, add_zero] at h1
    exact (Prod.mk.inj h1).2
  · rintro rfl x y
    change (A.d x, (0 : A.carrier →ₗ[k] B.carrier) x + B.d y) = (A.d x, B.d y)
    rw [LinearMap.zero_apply, zero_add]

/-- If `x` is a cycle of `A`, the differential of `(A → B)` sends `(x, 0)` to `(0, f x)`. -/
theorem cone_d_inl (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (x : A.carrier) (hx : A.d x = 0) :
    (BimoduleComplex.cone A B f hf hd).d (x, 0) = (0, f x) := by
  change (A.d x, f x + B.d 0) = (0, f x)
  rw [hx, map_zero, add_zero]

/-- The projection of `(A → B)` onto `A` commutes with the differentials: `A` is the quotient of
`(A → B)` by the subcomplex `B`. -/
theorem cone_d_fst (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (m : (BimoduleComplex.cone A B f hf hd).carrier) :
    ((BimoduleComplex.cone A B f hf hd).d m).1 = A.d m.1 :=
  rfl

/-- A cycle `x` of `A` is the first component of a cycle of `(A → B)` exactly when `f x` is a
boundary of `B`: the sequence `H(A → B) → H(A) → H(B)` of the projection and of `f` is exact. -/
theorem exists_cone_d_eq_zero_iff (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (x : A.carrier) (hx : A.d x = 0) :
    (∃ y : B.carrier, (BimoduleComplex.cone A B f hf hd).d (x, y) = 0) ↔
      ∃ y : B.carrier, B.d y = f x := by
  constructor
  · rintro ⟨y, hy⟩
    have h2 : f x + B.d y = 0 := congrArg Prod.snd hy
    exact ⟨-y, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact h2⟩
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    change (A.d x, f x + B.d (-y)) = 0
    rw [hx, map_neg, hy, add_neg_cancel]
    rfl

/-- The image `(0, y)` of an element `y` of `B` is a boundary of `(A → B)` exactly when `y`
differs by a boundary of `B` from the image under `f` of a cycle of `A`: the sequence
`H(A) → H(B) → H(A → B)` of `f` and of the inclusion is exact. -/
theorem exists_cone_d_eq_inr_iff (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (y : B.carrier) :
    (∃ m, (BimoduleComplex.cone A B f hf hd).d m = (0, y)) ↔
      ∃ x : A.carrier, A.d x = 0 ∧ ∃ y' : B.carrier, B.d y' = y - f x := by
  constructor
  · rintro ⟨⟨x, y'⟩, h⟩
    have h1 : A.d x = 0 := congrArg Prod.fst h
    have h2 : f x + B.d y' = y := congrArg Prod.snd h
    exact ⟨x, h1, y', by rw [← h2, add_sub_cancel_left]⟩
  · rintro ⟨x, hx, y', hy'⟩
    refine ⟨(x, y'), ?_⟩
    change (A.d x, f x + B.d y') = (0, y)
    rw [hx, hy', add_sub_cancel]

/-- The complex `(A → B)` of a bijective map is exact: every cycle is a boundary. -/
theorem exists_cone_d_eq_of_bijective (A B : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (hbij : Function.Bijective f) (m : (BimoduleComplex.cone A B f hf hd).carrier)
    (hm : (BimoduleComplex.cone A B f hf hd).d m = 0) :
    ∃ m', (BimoduleComplex.cone A B f hf hd).d m' = m := by
  obtain ⟨x, y⟩ := m
  have h1 : A.d x = 0 := congrArg Prod.fst hm
  have h2 : f x + B.d y = 0 := congrArg Prod.snd hm
  obtain ⟨x', rfl⟩ := hbij.2 y
  have h3 : B.d (f x') + f (A.d x') = 0 := LinearMap.congr_fun hd x'
  have h4 : A.d x' = x := by
    refine hbij.1 ?_
    rw [← add_right_inj (B.d (f x')), h3, add_comm, h2]
  refine ⟨(x', 0), ?_⟩
  change (A.d x', f x' + B.d 0) = (x, f x')
  rw [h4, map_zero, add_zero]

/-- Homotopy invariance of the complex `(A → B)`: if `f' - f = d ∘ h - h ∘ d` for a homomorphism
of bimodules `h` of homological degree zero, then the complexes of `f'` and of `f` are homotopy
equivalent. -/
theorem cone_homotopyEquivalent_of_homotopic (A B : BimoduleComplex k n)
    (f f' h : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (hf' : A.IsHom B 1 f') (hd' : B.d ∘ₗ f' + f' ∘ₗ A.d = 0) (hh : A.IsHom B 0 h)
    (hff' : f' - f = B.d ∘ₗ h - h ∘ₗ A.d) :
    (BimoduleComplex.cone A B f' hf' hd').HomotopyEquivalent
      (BimoduleComplex.cone A B f hf hd) := by
  have hxl : ∀ i x, h (A.xl i x) = B.xl i (h x) := fun i x => LinearMap.congr_fun (hh.1 i) x
  have hxr : ∀ i x, h (A.xr i x) = B.xr i (h x) := fun i x => LinearMap.congr_fun (hh.2.1 i) x
  have hmem : ∀ a b x, x ∈ A.piece a b → h x ∈ B.piece a b := fun a b x hx => by
    have := hh.2.2 a b x hx
    rwa [add_zero] at this
  have hx : ∀ x, f' x + h (A.d x) = f x + B.d (h x) := fun x => by
    have h1 : f' x - f x = B.d (h x) - h (A.d x) := LinearMap.congr_fun hff' x
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  let Φ : (BimoduleComplex.cone A B f' hf' hd').carrier →ₗ[k]
      (BimoduleComplex.cone A B f hf hd).carrier :=
    (LinearMap.fst k A.carrier B.carrier).prod
      (LinearMap.snd k A.carrier B.carrier + h ∘ₗ LinearMap.fst k A.carrier B.carrier)
  let Ψ : (BimoduleComplex.cone A B f hf hd).carrier →ₗ[k]
      (BimoduleComplex.cone A B f' hf' hd').carrier :=
    (LinearMap.fst k A.carrier B.carrier).prod
      (LinearMap.snd k A.carrier B.carrier - h ∘ₗ LinearMap.fst k A.carrier B.carrier)
  refine ⟨Φ, Ψ, 0, 0, ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩, ?_,
    ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change B.xl i m.2 + h (A.xl i m.1) = B.xl i (m.2 + h m.1)
    rw [hxl, map_add]
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change B.xr i m.2 + h (A.xr i m.1) = B.xr i (m.2 + h m.1)
    rw [hxr, map_add]
  · rw [add_zero]
    exact ⟨hm.1, add_mem hm.2 (hmem a b m.1 hm.1)⟩
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change f' m.1 + B.d m.2 + h (A.d m.1) = f m.1 + B.d (m.2 + h m.1)
    rw [map_add, add_right_comm, hx]
    abel
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change B.xl i m.2 - h (A.xl i m.1) = B.xl i (m.2 - h m.1)
    rw [hxl, map_sub]
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change B.xr i m.2 - h (A.xr i m.1) = B.xr i (m.2 - h m.1)
    rw [hxr, map_sub]
  · rw [add_zero]
    exact ⟨hm.1, sub_mem hm.2 (hmem a b m.1 hm.1)⟩
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change f m.1 + B.d m.2 - h (A.d m.1) = f' m.1 + B.d (m.2 - h m.1)
    rw [map_sub, eq_sub_of_add_eq (hx m.1)]
    abel
  · exact ⟨fun i => by simp, fun i => by simp, fun a b m _ => by simp⟩
  · exact ⟨fun i => by simp, fun i => by simp, fun a b m _ => by simp⟩
  · refine LinearMap.ext fun m => ?_
    have h1 : Ψ (Φ m) = m := Prod.ext rfl (by
      change m.2 + h m.1 - h m.1 = m.2
      rw [add_sub_cancel_right])
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h1, LinearMap.id_apply, sub_self,
      LinearMap.comp_zero, LinearMap.zero_comp, add_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun m => ?_
    have h1 : Φ (Ψ m) = m := Prod.ext rfl (by
      change m.2 - h m.1 + h m.1 = m.2
      rw [sub_add_cancel])
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h1, LinearMap.id_apply, sub_self,
      LinearMap.comp_zero, LinearMap.zero_comp, add_zero, LinearMap.zero_apply]

/-- The complex `(A → B)` depends on the map only up to an invertible scalar. -/
theorem cone_homotopyEquivalent_of_eq_smul (A B : BimoduleComplex k n)
    (f f' : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (hf' : A.IsHom B 1 f') (hd' : B.d ∘ₗ f' + f' ∘ₗ A.d = 0) (c : kˣ) (h : f' = (c : k) • f) :
    (BimoduleComplex.cone A B f' hf' hd').HomotopyEquivalent
      (BimoduleComplex.cone A B f hf hd) := by
  subst h
  refine ⟨LinearMap.id.prodMap ((↑c⁻¹ : k) • LinearMap.id), LinearMap.id.prodMap
    ((c : k) • LinearMap.id), 0, 0, ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩, ?_,
    ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun m => Prod.ext rfl (map_smul (B.xl i) (↑c⁻¹ : k) m.2).symm
  · exact LinearMap.ext fun m => Prod.ext rfl (map_smul (B.xr i) (↑c⁻¹ : k) m.2).symm
  · rw [add_zero]
    exact ⟨hm.1, Submodule.smul_mem _ _ hm.2⟩
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change (↑c⁻¹ : k) • ((c : k) • f m.1 + B.d m.2) = f m.1 + B.d ((↑c⁻¹ : k) • m.2)
    rw [smul_add, smul_smul, Units.inv_mul, one_smul, map_smul]
  · exact LinearMap.ext fun m => Prod.ext rfl (map_smul (B.xl i) (c : k) m.2).symm
  · exact LinearMap.ext fun m => Prod.ext rfl (map_smul (B.xr i) (c : k) m.2).symm
  · rw [add_zero]
    exact ⟨hm.1, Submodule.smul_mem _ _ hm.2⟩
  · refine LinearMap.ext fun m => Prod.ext rfl ?_
    change (c : k) • (f m.1 + B.d m.2) = (c : k) • f m.1 + B.d ((c : k) • m.2)
    rw [smul_add, map_smul]
  · exact ⟨fun i => by simp, fun i => by simp, fun a b m _ => by simp⟩
  · exact ⟨fun i => by simp, fun i => by simp, fun a b m _ => by simp⟩
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_eq_zero]
    refine LinearMap.ext fun m => Prod.ext rfl ?_
    change (c : k) • (↑c⁻¹ : k) • m.2 = m.2
    rw [smul_smul, Units.mul_inv, one_smul]
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_eq_zero]
    refine LinearMap.ext fun m => Prod.ext rfl ?_
    change (↑c⁻¹ : k) • (c : k) • m.2 = m.2
    rw [smul_smul, Units.inv_mul, one_smul]

/-- Tensoring on the right commutes with the complex `(A → B)`: the complex `(A → B) ⊗ X` is
homotopy equivalent to the complex `(A ⊗ X → B ⊗ X)` of the map `f ⊗ 1`. -/
theorem cone_tensor_homotopyEquivalent (A B X : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) :
    ∃ (g : (A.tensor X).carrier →ₗ[k] (B.tensor X).carrier)
      (hg : (A.tensor X).IsHom (B.tensor X) 1 g)
      (hdg : (B.tensor X).d ∘ₗ g + g ∘ₗ (A.tensor X).d = 0),
      (∀ (a : A.carrier) (x : X.carrier),
        g ((BimoduleComplex.tensorKer A X).mkQ (a ⊗ₜ[k] x)) =
          (BimoduleComplex.tensorKer B X).mkQ (f a ⊗ₜ[k] x)) ∧
      ((BimoduleComplex.cone A B f hf hd).tensor X).HomotopyEquivalent
        (BimoduleComplex.cone (A.tensor X) (B.tensor X) g hg hdg) :=
  ⟨BimoduleComplex.tensorRightMap A B X f hf, BimoduleComplex.isHom_tensorRightMap A B X f hf,
    BimoduleComplex.tensorRightMap_anticomm A B X f hf hd, fun _ _ => rfl,
    BimoduleComplex.HtpyEquiv.homotopyEquivalent
      ⟨BimoduleComplex.HtpyData.coneTensor A B X f hf hd⟩⟩

/-- The complex `Cone(x_i Id_C)` of Definition 4.8 of Elias and Hogancamp: left multiplication by
a variable is a homomorphism of bimodules `Q² T⁻¹ C → C` of homological degree one which
anticommutes with the differentials, and the differential of its complex is that of the mapping
cone, `(a, b) ↦ (-d a, x_i a + d b)`. -/
theorem exists_cone_xl (C : BimoduleComplex k n) (i : Fin n) :
    let f : (C.shift 2 (-1)).carrier →ₗ[k] C.carrier := C.xl i
    ∃ (hf : (C.shift 2 (-1)).IsHom C 1 f) (hd : C.d ∘ₗ f + f ∘ₗ (C.shift 2 (-1)).d = 0),
      ∀ a b : C.carrier,
        (BimoduleComplex.cone (C.shift 2 (-1)) C f hf hd).d (a, b) =
          (-C.d a, C.xl i a + C.d b) := by
  intro f
  have hs : ∀ a : C.carrier, (C.shift 2 (-1)).d a = -C.d a := fun a => by
    change (((-1 : ℤ).negOnePow : ℤ) : k) • C.d a = -C.d a
    rw [Int.negOnePow_neg, Int.negOnePow_one]
    simp
  refine ⟨⟨fun j => C.xl_comm i j, fun j => C.xl_xr_comm i j, fun a b m hm => ?_⟩, ?_, ?_⟩
  · have h := C.xl_mem i _ _ m hm
    rwa [show a - 2 + 2 = a by ring, show b - -1 = b + 1 by ring] at h
  · refine LinearMap.ext fun (a : C.carrier) => ?_
    have h1 : C.xl i ((C.shift 2 (-1)).d a) = C.xl i (-C.d a) := congrArg (C.xl i) (hs a)
    have h2 : C.d (C.xl i a) + C.xl i (-C.d a) = 0 := by
      rw [map_neg, C.d_xl_apply, add_neg_cancel]
    exact (congrArg (fun z => C.d (C.xl i a) + z) h1).trans h2
  · intro a b
    exact Prod.ext (hs a) rfl

/-- The differential of `Cone(x_i Id_C)` is `(a, b) ↦ (-d a, x_i a + d b)`, whatever the proofs
that left multiplication by `x_i` is a homomorphism anticommuting with the differentials. -/
theorem cone_xl_d_apply (C : BimoduleComplex k n) (i : Fin n)
    (f : (C.shift 2 (-1)).carrier →ₗ[k] C.carrier) (hfx : ∀ a, f a = C.xl i a)
    (hf : (C.shift 2 (-1)).IsHom C 1 f) (hd : C.d ∘ₗ f + f ∘ₗ (C.shift 2 (-1)).d = 0)
    (a b : C.carrier) :
    (BimoduleComplex.cone (C.shift 2 (-1)) C f hf hd).d (a, b) = (-C.d a, C.xl i a + C.d b) := by
  have hs : (C.shift 2 (-1)).d a = -C.d a := by
    change (((-1 : ℤ).negOnePow : ℤ) : k) • C.d a = -C.d a
    rw [Int.negOnePow_neg, Int.negOnePow_one]
    simp
  exact Prod.ext hs (congrArg (fun z => z + C.d b) (hfx a))

/-- Remark 4.9 of Elias and Hogancamp on homology, first half: if `x_i` acts injectively on the
left of `C`, the projection `(a, b) ↦ b mod x_i C` from `Cone(x_i Id_C)` to `C / x_i C` is
surjective on homology. Every `b` whose differential lies in `x_i C`, a cycle of `C / x_i C`, is
the second component of a cycle of the cone. -/
theorem cone_xl_exists_cycle (C : BimoduleComplex k n) (i : Fin n)
    (f : (C.shift 2 (-1)).carrier →ₗ[k] C.carrier) (hfx : ∀ a, f a = C.xl i a)
    (hf : (C.shift 2 (-1)).IsHom C 1 f) (hd : C.d ∘ₗ f + f ∘ₗ (C.shift 2 (-1)).d = 0)
    (hinj : Function.Injective (C.xl i)) (b : C.carrier) (hb : ∃ e, C.d b = C.xl i e) :
    ∃ a : C.carrier, (BimoduleComplex.cone (C.shift 2 (-1)) C f hf hd).d (a, b) = 0 := by
  obtain ⟨e, he⟩ := hb
  refine ⟨-e, (cone_xl_d_apply C i f hfx hf hd (-e) b).trans ?_⟩
  have h1 : C.xl i (C.d e) = C.xl i 0 := by
    rw [← C.d_xl_apply, ← he, C.d_d_apply, map_zero]
  rw [map_neg, map_neg, neg_neg, hinj h1, he, neg_add_cancel]
  rfl

/-- Remark 4.9 of Elias and Hogancamp on homology, second half: if `x_i` acts injectively on the
left of `C`, the projection `(a, b) ↦ b mod x_i C` from `Cone(x_i Id_C)` to `C / x_i C` is
injective on homology. A cycle `(a, b)` of the cone is a boundary exactly when `b` is a boundary
modulo `x_i C`. -/
theorem cone_xl_boundary_iff (C : BimoduleComplex k n) (i : Fin n)
    (f : (C.shift 2 (-1)).carrier →ₗ[k] C.carrier) (hfx : ∀ a, f a = C.xl i a)
    (hf : (C.shift 2 (-1)).IsHom C 1 f) (hd : C.d ∘ₗ f + f ∘ₗ (C.shift 2 (-1)).d = 0)
    (hinj : Function.Injective (C.xl i)) (a b : C.carrier)
    (hab : (BimoduleComplex.cone (C.shift 2 (-1)) C f hf hd).d (a, b) = 0) :
    (∃ m, (BimoduleComplex.cone (C.shift 2 (-1)) C f hf hd).d m = (a, b)) ↔
      ∃ c e : C.carrier, b = C.d c + C.xl i e := by
  have hab' : (-C.d a, C.xl i a + C.d b) = ((0 : C.carrier), (0 : C.carrier)) :=
    (cone_xl_d_apply C i f hfx hf hd a b).symm.trans hab
  have h2 : C.xl i a + C.d b = 0 := congrArg Prod.snd hab'
  constructor
  · rintro ⟨⟨a', b'⟩, h⟩
    have h' : (-C.d a', C.xl i a' + C.d b') = (a, b) :=
      (cone_xl_d_apply C i f hfx hf hd a' b').symm.trans h
    have h3 : C.xl i a' + C.d b' = b := congrArg Prod.snd h'
    exact ⟨b', a', by rw [← h3, add_comm]⟩
  · rintro ⟨c, e, rfl⟩
    refine ⟨(e, c), (cone_xl_d_apply C i f hfx hf hd e c).trans ?_⟩
    have h3 : C.xl i (-C.d e) = C.xl i a := by
      rw [map_add, C.d_d_apply, zero_add, C.d_xl_apply] at h2
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact h2
    rw [hinj h3, add_comm]

/-- The example of the polynomial ring: the complex `Cone(x_i Id_R)` has differential
`(g, h) ↦ (0, x_i g)`. -/
theorem cone_regular_xl_d_apply (i : Fin n)
    (f : ((regular k n).shift 2 (-1)).carrier →ₗ[k] (regular k n).carrier)
    (hfx : ∀ g : MvPolynomial (Fin n) k, f g = MvPolynomial.X i * g)
    (hf : ((regular k n).shift 2 (-1)).IsHom (regular k n) 1 f)
    (hd : (regular k n).d ∘ₗ f + f ∘ₗ ((regular k n).shift 2 (-1)).d = 0)
    (g h : MvPolynomial (Fin n) k) :
    (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d (g, h) =
      (0, MvPolynomial.X i * g) := by
  refine Prod.ext ?_ ?_
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) = 0
    rw [smul_zero]
  · change (f g : MvPolynomial (Fin n) k) + 0 = MvPolynomial.X i * g
    rw [add_zero, hfx]

/-- The cycles of `Cone(x_i Id_R)` are the pairs `(0, h)`: multiplication by a variable is
injective on the polynomial ring. -/
theorem cone_regular_xl_d_eq_zero_iff (i : Fin n)
    (f : ((regular k n).shift 2 (-1)).carrier →ₗ[k] (regular k n).carrier)
    (hfx : ∀ g : MvPolynomial (Fin n) k, f g = MvPolynomial.X i * g)
    (hf : ((regular k n).shift 2 (-1)).IsHom (regular k n) 1 f)
    (hd : (regular k n).d ∘ₗ f + f ∘ₗ ((regular k n).shift 2 (-1)).d = 0)
    (g h : MvPolynomial (Fin n) k) :
    (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d (g, h) = 0 ↔
      g = 0 := by
  constructor
  · intro h0
    have h1 : MvPolynomial.X i * g = 0 :=
      congrArg Prod.snd ((cone_regular_xl_d_apply i f hfx hf hd g h).symm.trans h0)
    exact (MvPolynomial.isRegular_X (n := i)).left.mul_left_eq_zero_iff.mp h1
  · rintro rfl
    have h1 : ((0 : MvPolynomial (Fin n) k), MvPolynomial.X i * (0 : MvPolynomial (Fin n) k)) =
        ((0, 0) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) := by rw [mul_zero]
    exact (cone_regular_xl_d_apply i f hfx hf hd 0 h).trans h1

/-- The boundaries of `Cone(x_i Id_R)` are the pairs `(0, h)` with `h` divisible by `x_i`. With
the cycles `(0, h)`, the homology of `Cone(x_i Id_R)` is `R / x_i R`, as Remark 4.9 of Elias and
Hogancamp says. -/
theorem exists_cone_regular_xl_d_eq_iff (i : Fin n)
    (f : ((regular k n).shift 2 (-1)).carrier →ₗ[k] (regular k n).carrier)
    (hfx : ∀ g : MvPolynomial (Fin n) k, f g = MvPolynomial.X i * g)
    (hf : ((regular k n).shift 2 (-1)).IsHom (regular k n) 1 f)
    (hd : (regular k n).d ∘ₗ f + f ∘ₗ ((regular k n).shift 2 (-1)).d = 0)
    (g h : MvPolynomial (Fin n) k) :
    (∃ m, (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d m =
      (g, h)) ↔ g = 0 ∧ MvPolynomial.X i ∣ h := by
  constructor
  · rintro ⟨⟨(g' : MvPolynomial (Fin n) k), (h' : MvPolynomial (Fin n) k)⟩, hm⟩
    have h1 : ((0 : MvPolynomial (Fin n) k), MvPolynomial.X i * g') = (g, h) :=
      (cone_regular_xl_d_apply i f hfx hf hd g' h').symm.trans hm
    exact ⟨(congrArg Prod.fst h1).symm, ⟨g', (congrArg Prod.snd h1).symm⟩⟩
  · rintro ⟨rfl, g', rfl⟩
    exact ⟨(g', 0), cone_regular_xl_d_apply i f hfx hf hd g' 0⟩

/-- The homology `R / x_i R` of `Cone(x_i Id_R)` lies in homological degree zero: a cycle of
bidegree `(a, b)` with `b ≠ 0` is a boundary. -/
theorem exists_cone_regular_xl_d_eq_of_ne (i : Fin n)
    (f : ((regular k n).shift 2 (-1)).carrier →ₗ[k] (regular k n).carrier)
    (hfx : ∀ g : MvPolynomial (Fin n) k, f g = MvPolynomial.X i * g)
    (hf : ((regular k n).shift 2 (-1)).IsHom (regular k n) 1 f)
    (hd : (regular k n).d ∘ₗ f + f ∘ₗ ((regular k n).shift 2 (-1)).d = 0)
    (a b : ℤ) (hb : b ≠ 0) (g h : MvPolynomial (Fin n) k)
    (hm : (g, h) ∈
      (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).piece a b)
    (h0 : (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d (g, h) =
      0) :
    ∃ m, (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d m =
      (g, h) := by
  have h1 : g = 0 := (cone_regular_xl_d_eq_zero_iff i f hfx hf hd g h).1 h0
  have h2 : h ∈ (if b = 0 then polyPiece k n a else ⊥) := hm.2
  rw [if_neg hb] at h2
  have h3 : h = 0 := (Submodule.mem_bot k).1 h2
  exact (exists_cone_regular_xl_d_eq_iff i f hfx hf hd g h).2 ⟨h1, h3 ▸ dvd_zero _⟩

/-- Over a non-trivial ring the class of `1` in the homology `R / x_i R` of `Cone(x_i Id_R)` is
not zero and has internal and homological degree zero: the pair `(0, 1)` lies in bidegree
`(0, 0)` and is not a boundary. -/
theorem cone_regular_xl_one_mem_piece [Nontrivial k] (i : Fin n)
    (f : ((regular k n).shift 2 (-1)).carrier →ₗ[k] (regular k n).carrier)
    (hfx : ∀ g : MvPolynomial (Fin n) k, f g = MvPolynomial.X i * g)
    (hf : ((regular k n).shift 2 (-1)).IsHom (regular k n) 1 f)
    (hd : (regular k n).d ∘ₗ f + f ∘ₗ ((regular k n).shift 2 (-1)).d = 0) :
    ((0 : MvPolynomial (Fin n) k), (1 : MvPolynomial (Fin n) k)) ∈
        (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).piece 0 0 ∧
      ¬ ∃ m, (BimoduleComplex.cone ((regular k n).shift 2 (-1)) (regular k n) f hf hd).d m =
        ((0 : MvPolynomial (Fin n) k), (1 : MvPolynomial (Fin n) k)) := by
  refine ⟨⟨zero_mem _, ?_⟩, fun hex => ?_⟩
  · change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥)
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  · obtain ⟨-, c, hc⟩ := (exists_cone_regular_xl_d_eq_iff i f hfx hf hd 0 1).1 hex
    have hc0 := congrArg (MvPolynomial.coeff (0 : Fin n →₀ ℕ)) hc
    rw [MvPolynomial.coeff_zero_one, MvPolynomial.coeff_X_mul'] at hc0
    simp at hc0

/-! ### The complexes of the crossings -/

/-- The differential of the complex of a positive crossing, in the normalisation of Elias and
Hogancamp, is the multiplication map from `B_i` to `R`. -/
theorem positiveEH_d_apply (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (f : MvPolynomial (Fin n) k) :
    (positiveEH k n i).d (t, f) = (0, mulMap k n i t) := by
  change ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
    mulMap k n i t + (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero]
  rfl

/-- The differential of the complex of a negative crossing, in the normalisation of Elias and
Hogancamp, multiplies by `x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem negativeEH_d_apply (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (negativeEH k n i).d (f, t) = (0, (f ⊗ₜ[invariants k n i] 1) * unitElement k n i) := by
  change ((((-1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k),
    unitMap k n i f + (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero, unitMap_apply]
  rfl

/-- The differential of the complex of a positive crossing, in the normalisation of Hogancamp and
Mellit, is the multiplication map from `B_i` to `R`. -/
theorem positiveHM_d_apply (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (f : MvPolynomial (Fin n) k) :
    (positiveHM k n i).d (t, f) = (0, mulMap k n i t) := by
  change ((((-1 : ℤ).negOnePow : ℤ) : k) •
      (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
    mulMap k n i t + (0 : MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero]
  rfl

/-- The differential of the complex of a negative crossing, in the normalisation of Hogancamp and
Mellit, multiplies by `x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem negativeHM_d_apply (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (negativeHM k n i).d (f, t) = (0, (f ⊗ₜ[invariants k n i] 1) * unitElement k n i) := by
  change ((0 : MvPolynomial (Fin n) k),
    unitMap k n i f + (((1 : ℤ).negOnePow : ℤ) : k) •
      (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero, unitMap_apply]
  rfl

/-- On a pure tensor the differential of the complex of a positive crossing is the product of the
two factors. -/
theorem positiveEH_d_tmul (i : Fin (n - 1)) (g h f : MvPolynomial (Fin n) k) :
    (positiveEH k n i).d (g ⊗ₜ[invariants k n i] h, f) = (0, g * h) := by
  rw [positiveEH_d_apply, mulMap_tmul]

/-- The differentials of the two crossings compose to the root `x_lo - x_hi`: the differential of
the negative crossing sends a polynomial `f` to `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)` in `B_i`, and the
differential of the positive crossing sends this element to `f * (x_lo - x_hi)`. -/
theorem positiveEH_d_negativeEH_d (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (positiveEH k n i).d (((negativeEH k n i).d (f, t)).2, g) =
      (0, f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i))) := by
  have h1 : ((negativeEH k n i).d (f, t)).2 =
      (f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i :=
    congrArg Prod.snd (negativeEH_d_apply i f t)
  have h2 : mulMap k n i
      ((f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i) =
      f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) := by
    rw [mulMap_mul, mulMap_tmul, mul_one, unitElement, map_sub, mulMap_tmul, mulMap_tmul,
      mul_one, one_mul]
  exact (congrArg (fun x => (positiveEH k n i).d (x, g)) h1).trans
    ((positiveEH_d_apply i _ g).trans (congrArg (Prod.mk 0) h2))

/-- In the normalisation of Hogancamp and Mellit the map of a positive crossing multiplies the two
factors of a pure tensor. -/
theorem positiveHM_d_tmul (i : Fin (n - 1)) (g h f : MvPolynomial (Fin n) k) :
    (positiveHM k n i).d (g ⊗ₜ[invariants k n i] h, f) = (0, g * h) := by
  rw [positiveHM_d_apply, mulMap_tmul]

/-- In the normalisation of Hogancamp and Mellit the maps of the two crossings compose to the
positive root: a polynomial `f` goes to `f * (x_lo - x_hi)`. -/
theorem positiveHM_d_negativeHM_d (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (positiveHM k n i).d (((negativeHM k n i).d (f, t)).2, g) =
      (0, f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i))) := by
  have h1 : ((negativeHM k n i).d (f, t)).2 =
      (f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i :=
    congrArg Prod.snd (negativeHM_d_apply i f t)
  have h2 : mulMap k n i
      ((f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i) =
      f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) := by
    rw [mulMap_mul, mulMap_tmul, mul_one, unitElement, map_sub, mulMap_tmul, mulMap_tmul,
      mul_one, one_mul]
  exact (congrArg (fun x => (positiveHM k n i).d (x, g)) h1).trans
    ((positiveHM_d_apply i _ g).trans (congrArg (Prod.mk 0) h2))

/-- In the normalisation of Elias and Hogancamp the complex of a positive crossing has `B_i` in
homological degree `0` and `R(1)` in homological degree `1`: its part of bidegree `(a, b)` is
the part of degree `a + 1` of `R ⊗ R` when `b = 0`, and the polynomials of degree `a + 1`
when `b = 1`. -/
theorem positiveEH_piece (i : Fin (n - 1)) (a b : ℤ) :
    (positiveEH k n i).piece a b =
      (if b = 0 then soergelPiece k n i (a + 1) else ⊥).prod
        (if b = 1 then polyPiece k n (a + 1) else ⊥) := by
  change (if b = 0 then soergelPiece k n i (a + 1) else ⊥).prod
    (if b - 1 = 0 then polyPiece k n (a - -1) else ⊥) = _
  rw [sub_neg_eq_add]
  simp only [sub_eq_zero]

/-- In the normalisation of Elias and Hogancamp the complex of a negative crossing has `R(-1)`
in homological degree `-1` and `B_i` in homological degree `0`. -/
theorem negativeEH_piece (i : Fin (n - 1)) (a b : ℤ) :
    (negativeEH k n i).piece a b =
      (if b = -1 then polyPiece k n (a - 1) else ⊥).prod
        (if b = 0 then soergelPiece k n i (a + 1) else ⊥) := by
  change (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥).prod
    (if b = 0 then soergelPiece k n i (a + 1) else ⊥) = _
  simp only [sub_eq_zero]

/-- In the normalisation of Hogancamp and Mellit the complex of a positive crossing has `B_i(-1)`
in homological degree `-1` and `R` in homological degree `0`. -/
theorem positiveHM_piece (i : Fin (n - 1)) (a b : ℤ) :
    (positiveHM k n i).piece a b =
      (if b = -1 then soergelPiece k n i a else ⊥).prod
        (if b = 0 then polyPiece k n a else ⊥) := by
  change (if b - -1 = 0 then soergelPiece k n i (a - 1 + 1) else ⊥).prod
    (if b = 0 then polyPiece k n a else ⊥) = _
  rw [sub_add_cancel]
  simp only [sub_eq_zero]

/-- In the normalisation of Hogancamp and Mellit the complex of a negative crossing has `R` in
homological degree `0` and `B_i(1)` in homological degree `1`. -/
theorem negativeHM_piece (i : Fin (n - 1)) (a b : ℤ) :
    (negativeHM k n i).piece a b =
      (if b = 0 then polyPiece k n a else ⊥).prod
        (if b = 1 then soergelPiece k n i (a + 2) else ⊥) := by
  change (if b = 0 then polyPiece k n a else ⊥).prod
    (if b - 1 = 0 then soergelPiece k n i (a - -1 + 1) else ⊥) = _
  rw [sub_neg_eq_add, show a + 1 + 1 = a + 2 by ring]
  simp only [sub_eq_zero]

/-- The two normalisations of the complex of a positive crossing have the same underlying
bimodule and the same differential, and the gradings differ by the shift `Q⁻¹ T`: an element has
bidegree `(a, b)` in the complex of Elias and Hogancamp exactly when it has bidegree
`(a + 1, b - 1)` in the complex of Hogancamp and Mellit. -/
theorem mem_positiveEH_piece_iff (i : Fin (n - 1)) (a b : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (f : MvPolynomial (Fin n) k) :
    (t, f) ∈ (positiveEH k n i).piece a b ↔ (t, f) ∈ (positiveHM k n i).piece (a + 1) (b - 1) := by
  rw [positiveEH_piece, positiveHM_piece]
  simp only [sub_eq_iff_eq_add, neg_add_cancel, zero_add]
  exact Iff.rfl

/-- The two normalisations of the complex of a negative crossing have the same underlying
bimodule and the same differential, and the gradings differ by the shift `Q T⁻¹`: an element has
bidegree `(a, b)` in the complex of Elias and Hogancamp exactly when it has bidegree
`(a - 1, b + 1)` in the complex of Hogancamp and Mellit. -/
theorem mem_negativeEH_piece_iff (i : Fin (n - 1)) (a b : ℤ) (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (f, t) ∈ (negativeEH k n i).piece a b ↔ (f, t) ∈ (negativeHM k n i).piece (a - 1) (b + 1) := by
  rw [negativeEH_piece, negativeHM_piece]
  rw [show a - 1 + 2 = a + 1 by ring]
  simp only [add_eq_zero_iff_eq_neg, add_eq_right]
  exact Iff.rfl

/-! ### The maps of the crossings are determined up to a scalar by their degrees -/

/-- A polynomial of degree zero is a constant. -/
theorem exists_eq_C {p : MvPolynomial (Fin n) k} (hp : p ∈ polyPiece k n 0) :
    ∃ c : k, p = MvPolynomial.C c := by
  refine ⟨p.coeff 0, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · rw [← h]
  · by_contra h0
    have := (mem_polyPiece_iff k n).1 hp d h0
    exact h ((Finsupp.degree_eq_zero_iff d).1 (by omega)).symm

/-- A homomorphism of bimodules from `B_i` to `R` is determined by the image of `1 ⊗ 1`. -/
theorem eq_mul_mulMap (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k)
    (hl : ∀ j t, f (MvPolynomial.X j ⊗ₜ[invariants k n i] 1 * t) = MvPolynomial.X j * f t)
    (hr : ∀ j t, f (1 ⊗ₜ[invariants k n i] MvPolynomial.X j * t) = MvPolynomial.X j * f t)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    f t = f 1 * mulMap k n i t := by
  have h1 : ∀ g t, f (g ⊗ₜ[invariants k n i] 1 * t) = g * f t := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a =>
      intro t
      rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, ← TensorProduct.smul_tmul',
        ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => exact fun t => by rw [add_tmul, add_mul, map_add, hp, hq, add_mul]
    | mul_X p j hp =>
      intro t
      rw [← mul_one (1 : MvPolynomial (Fin n) k), ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
        hp, hl, mul_assoc]
  have h2 : ∀ g t, f (1 ⊗ₜ[invariants k n i] g * t) = g * f t := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a =>
      intro t
      rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul,
        ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => exact fun t => by rw [tmul_add, add_mul, map_add, hp, hq, add_mul]
    | mul_X p j hp =>
      intro t
      rw [← mul_one (1 : MvPolynomial (Fin n) k), ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
        hp, hr, mul_assoc]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | tmul g h =>
    rw [mulMap_tmul, ← mul_one g, ← one_mul h, ← Algebra.TensorProduct.tmul_mul_tmul, h1,
      ← mul_one ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] h), h2]
    ring

/-- A homomorphism of bimodules from `R` to `B_i` that sends `1` to an element of polynomial degree
two is a multiple of `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem exists_eq_smul_unitMap (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (hl : ∀ j g, f (MvPolynomial.X j * g) = MvPolynomial.X j ⊗ₜ[invariants k n i] 1 * f g)
    (hr : ∀ j g, f (MvPolynomial.X j * g) = 1 ⊗ₜ[invariants k n i] MvPolynomial.X j * f g)
    (hd : ∀ g ∈ polyPiece k n 0, f g ∈ soergelPiece k n i 2) : ∃ c : k, f = c • unitMap k n i := by
  have hx : Crossing.xi k n i (lo n i) * f 1 = 0 := by
    rw [Crossing.xi, sub_mul, ← hl, ← hr, sub_self]
  obtain ⟨c, hc⟩ := exists_eq_C (Crossing.nu_mem k n i (hd 1 (one_mem_polyPiece k n)))
  have h : f 1 = c • unitElement k n i := by
    rw [← sub_eq_zero]
    refine Crossing.eq_zero_of_xi_mul_eq_zero k n i ?_ ?_
    · rw [mul_sub, hx, mul_smul_comm, Crossing.xi_mul_unitElement, smul_zero, sub_zero]
    · rw [map_sub, Crossing.mulMap_eq_of_xi_mul_eq_zero k n i hx, hc, map_smul,
        Crossing.mulMap_unitElement, MvPolynomial.smul_eq_C_mul, mul_comm, sub_self]
  refine ⟨c, LinearMap.ext fun g => ?_⟩
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, h,
      LinearMap.smul_apply, unitMap_apply, ← Algebra.TensorProduct.one_def, one_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [mul_comm, hl, hp, LinearMap.smul_apply, LinearMap.smul_apply, unitMap_X_mul,
      mul_smul_comm]

/-- A homomorphism of bimodules from `B_i` to `R` that sends `1 ⊗ 1` to a constant is a multiple of
the multiplication. -/
theorem exists_eq_smul_mulMap (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k)
    (hl : ∀ j t, f (MvPolynomial.X j ⊗ₜ[invariants k n i] 1 * t) = MvPolynomial.X j * f t)
    (hr : ∀ j t, f (1 ⊗ₜ[invariants k n i] MvPolynomial.X j * t) = MvPolynomial.X j * f t)
    (hd : ∀ t ∈ soergelPiece k n i 0, f t ∈ polyPiece k n 0) : ∃ c : k, f = c • mulMap k n i := by
  obtain ⟨c, hc⟩ := exists_eq_C (hd 1 (Crossing.incl_mem k n i (one_mem_polyPiece k n)))
  exact ⟨c, LinearMap.ext fun t => by
    rw [eq_mul_mulMap i f hl hr, hc, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul]⟩

/-- The choice of the map of a positive crossing is harmless: up to homotopy equivalence every
homomorphism of bimodules `B_i → R(1)` of homological degree one that is not a multiple of another
map by a non-unit gives the complex of Elias and Hogancamp. -/
theorem cone_homotopyEquivalent_positiveEH (i : Fin (n - 1))
    (f : (soergel k n i).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier)
    (hf : (soergel k n i).IsHom ((regular k n).shift (-1) 1) 1 f)
    (hd : ((regular k n).shift (-1) 1).d ∘ₗ f + f ∘ₗ (soergel k n i).d = 0)
    (h : ∀ (a : k) (g : (soergel k n i).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier),
      f = a • g → IsUnit a) :
    (BimoduleComplex.cone (soergel k n i) ((regular k n).shift (-1) 1) f hf
      hd).HomotopyEquivalent (positiveEH k n i) := by
  have hA : (soergel k n i).piece (-1) 0 = soergelPiece k n i 0 :=
    Crossing.soergel_piece_zero k n i (-1)
  have hB : ((regular k n).shift (-1) 1).piece (-1) (0 + 1) = polyPiece k n 0 :=
    regular_piece_zero k n 0
  have hm : ∀ t ∈ soergelPiece k n i 0, f t ∈ polyPiece k n 0 := fun t ht =>
    hB ▸ hf.2.2 (-1) 0 t (hA ▸ ht)
  obtain ⟨c, hc⟩ := exists_eq_smul_mulMap i f (fun j t => LinearMap.congr_fun (hf.1 j) t)
    (fun j t => LinearMap.congr_fun (hf.2.1 j) t) hm
  obtain ⟨m, hm⟩ : ∃ m : (soergel k n i).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier,
    m = mulMap k n i := ⟨_, rfl⟩
  have hfm : f = c • m := LinearMap.ext fun t => by
    rw [hm]
    exact LinearMap.congr_fun hc t
  obtain ⟨u, rfl⟩ := h c m hfm
  subst hm
  exact cone_homotopyEquivalent_of_eq_smul _ _ _ f _ _ hf hd u hfm

/-- The choice of the map of a negative crossing is harmless in the same way: every such map
`R(-1) → B_i` gives the complex of Elias and Hogancamp. -/
theorem cone_homotopyEquivalent_negativeEH (i : Fin (n - 1))
    (f : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (soergel k n i).carrier)
    (hf : ((regular k n).shift 1 (-1)).IsHom (soergel k n i) 1 f)
    (hd : (soergel k n i).d ∘ₗ f + f ∘ₗ ((regular k n).shift 1 (-1)).d = 0)
    (h : ∀ (a : k) (g : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (soergel k n i).carrier),
      f = a • g → IsUnit a) :
    (BimoduleComplex.cone ((regular k n).shift 1 (-1)) (soergel k n i) f hf
      hd).HomotopyEquivalent (negativeEH k n i) := by
  have hA : ((regular k n).shift 1 (-1)).piece 1 (-1) = polyPiece k n 0 :=
    regular_piece_zero k n 0
  have hB : (soergel k n i).piece 1 (-1 + 1) = soergelPiece k n i 2 :=
    Crossing.soergel_piece_zero k n i 1
  have hm : ∀ g ∈ polyPiece k n 0, f g ∈ soergelPiece k n i 2 := fun g hg =>
    hB ▸ hf.2.2 1 (-1) g (hA ▸ hg)
  obtain ⟨c, hc⟩ := exists_eq_smul_unitMap i f (fun j t => LinearMap.congr_fun (hf.1 j) t)
    (fun j t => LinearMap.congr_fun (hf.2.1 j) t) hm
  obtain ⟨m, hm⟩ : ∃ m : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (soergel k n i).carrier,
    m = unitMap k n i := ⟨_, rfl⟩
  have hfm : f = c • m := LinearMap.ext fun t => by
    rw [hm]
    exact LinearMap.congr_fun hc t
  obtain ⟨u, rfl⟩ := h c m hfm
  subst hm
  exact cone_homotopyEquivalent_of_eq_smul _ _ _ f _ _ hf hd u hfm

/-! ### Rouquier complexes -/

/-- The Rouquier complex of the empty word is the polynomial ring. -/
theorem rouquierEH_nil : rouquierEH k n [] = regular k n :=
  rfl

/-- The Rouquier complex of the empty word is the polynomial ring. -/
theorem rouquierHM_nil : rouquierHM k n [] = regular k n :=
  rfl

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of a word beginning with a
generator is `F(σ_i) ⊗ F(rest)`, where `F(σ_i) = (B_i → R(1))`: the bimodule `B_i` sits in
homological degree `0`, the bimodule `R(1)` in homological degree `1`, and the differential is the
multiplication map. -/
theorem rouquierEH_cons_true (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    rouquierEH k n ((i, true) :: w) = (positiveEH k n i).tensor (rouquierEH k n w) ∧
      (∀ (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
        (f : MvPolynomial (Fin n) k), (positiveEH k n i).d (t, f) = (0, mulMap k n i t)) ∧
      ∀ a b : ℤ, (positiveEH k n i).piece a b =
        (if b = 0 then soergelPiece k n i (a + 1) else ⊥).prod
          (if b = 1 then polyPiece k n (a + 1) else ⊥) :=
  ⟨rfl, positiveEH_d_apply i, positiveEH_piece i⟩

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of a word beginning with the
inverse of a generator is `F(σ_i⁻¹) ⊗ F(rest)`, where `F(σ_i⁻¹) = (R(-1) → B_i)`: the bimodule
`R(-1)` sits in homological degree `-1`, the bimodule `B_i` in homological degree `0`, and the
differential sends `f` to `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)`. -/
theorem rouquierEH_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    rouquierEH k n ((i, false) :: w) = (negativeEH k n i).tensor (rouquierEH k n w) ∧
      (∀ (f : MvPolynomial (Fin n) k)
        (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
        (negativeEH k n i).d (f, t) = (0, (f ⊗ₜ[invariants k n i] 1) * unitElement k n i)) ∧
      ∀ a b : ℤ, (negativeEH k n i).piece a b =
        (if b = -1 then polyPiece k n (a - 1) else ⊥).prod
          (if b = 0 then soergelPiece k n i (a + 1) else ⊥) :=
  ⟨rfl, negativeEH_d_apply i, negativeEH_piece i⟩

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of a word beginning with a
generator is `F(σ_i) ⊗ F(rest)`, where `F(σ_i) = (B_i(-1) → R)`: the bimodule `B_i(-1)` sits in
homological degree `-1`, the bimodule `R` in homological degree `0`, and the differential is the
multiplication map. -/
theorem rouquierHM_cons_true (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    rouquierHM k n ((i, true) :: w) = (positiveHM k n i).tensor (rouquierHM k n w) ∧
      (∀ (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
        (f : MvPolynomial (Fin n) k), (positiveHM k n i).d (t, f) = (0, mulMap k n i t)) ∧
      ∀ a b : ℤ, (positiveHM k n i).piece a b =
        (if b = -1 then soergelPiece k n i a else ⊥).prod
          (if b = 0 then polyPiece k n a else ⊥) :=
  ⟨rfl, positiveHM_d_apply i, positiveHM_piece i⟩

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of a word beginning with
the inverse of a generator is `F(σ_i⁻¹) ⊗ F(rest)`, where `F(σ_i⁻¹) = (R → B_i(1))`: the bimodule
`R` sits in homological degree `0`, the bimodule `B_i(1)` in homological degree `1`, and the
differential sends `f` to `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)`. -/
theorem rouquierHM_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    rouquierHM k n ((i, false) :: w) = (negativeHM k n i).tensor (rouquierHM k n w) ∧
      (∀ (f : MvPolynomial (Fin n) k)
        (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
        (negativeHM k n i).d (f, t) = (0, (f ⊗ₜ[invariants k n i] 1) * unitElement k n i)) ∧
      ∀ a b : ℤ, (negativeHM k n i).piece a b =
        (if b = 0 then polyPiece k n a else ⊥).prod
          (if b = 1 then soergelPiece k n i (a + 2) else ⊥) :=
  ⟨rfl, negativeHM_d_apply i, negativeHM_piece i⟩

/-- In the Rouquier complex of a word beginning with `σ_i σ_i⁻¹` the differentials of the two
crossings are explicit: that of the positive crossing is the product `g ⊗ h ↦ g * h`, and it sends
the image `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)` of a polynomial `f` under the differential of the
negative crossing to `f * (x_lo - x_hi)`, so that the two maps `R → B_i → R` compose to the root
`x_lo - x_hi`. -/
theorem rouquierEH_true_false_d (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    rouquierEH k n ((i, true) :: (i, false) :: w) =
        (positiveEH k n i).tensor ((negativeEH k n i).tensor (rouquierEH k n w)) ∧
      (∀ g h f : MvPolynomial (Fin n) k,
        (positiveEH k n i).d (g ⊗ₜ[invariants k n i] h, f) = (0, g * h)) ∧
      ∀ (f g : MvPolynomial (Fin n) k)
        (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
        (positiveEH k n i).d (((negativeEH k n i).d (f, t)).2, g) =
          (0, f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i))) :=
  ⟨rfl, positiveEH_d_tmul i, positiveEH_d_negativeEH_d i⟩

/-- The complex of a positive crossing of Elias and Hogancamp lies in homological degrees `0`
and `1`. -/
theorem positiveEH_piece_eq_bot (i : Fin (n - 1)) (a b : ℤ) (hb : b < 0 ∨ 1 < b) :
    (positiveEH k n i).piece a b = ⊥ := by
  rw [positiveEH_piece, if_neg (by omega), if_neg (by omega), Submodule.prod_bot]
  rfl

/-- The complex of a negative crossing of Elias and Hogancamp lies in homological degrees `-1`
and `0`. -/
theorem negativeEH_piece_eq_bot (i : Fin (n - 1)) (a b : ℤ) (hb : b < -1 ∨ 0 < b) :
    (negativeEH k n i).piece a b = ⊥ := by
  rw [negativeEH_piece, if_neg (by omega), if_neg (by omega), Submodule.prod_bot]
  rfl

/-- The complex of a positive crossing of Hogancamp and Mellit lies in homological degrees `-1`
and `0`. -/
theorem positiveHM_piece_eq_bot (i : Fin (n - 1)) (a b : ℤ) (hb : b < -1 ∨ 0 < b) :
    (positiveHM k n i).piece a b = ⊥ := by
  rw [positiveHM_piece, if_neg (by omega), if_neg (by omega), Submodule.prod_bot]
  rfl

/-- The complex of a negative crossing of Hogancamp and Mellit lies in homological degrees `0`
and `1`. -/
theorem negativeHM_piece_eq_bot (i : Fin (n - 1)) (a b : ℤ) (hb : b < 0 ∨ 1 < b) :
    (negativeHM k n i).piece a b = ⊥ := by
  rw [negativeHM_piece, if_neg (by omega), if_neg (by omega), Submodule.prod_bot]
  rfl

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of a word vanishes in
homological degrees above the number of generators in the word. -/
theorem rouquierEH_piece_eq_bot_of_lt (w : List (Fin (n - 1) × Bool)) (a b : ℤ)
    (hb : ((w.countP fun x => x.2 : ℕ) : ℤ) < b) : (rouquierEH k n w).piece a b = ⊥ := by
  induction w generalizing a b with
  | nil =>
    change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    simp only [List.countP_nil, Nat.cast_zero] at hb
    omega
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · refine BimoduleComplex.tensor_piece_eq_bot_of_lt (negativeEH k n i) (rouquierEH k n w) 0
        ((w.countP fun x => x.2 : ℕ) : ℤ)
        (fun p q hq => negativeEH_piece_eq_bot i p q (Or.inr hq)) (fun a b hb => ih a b hb) a b ?_
      simpa using hb
    · refine BimoduleComplex.tensor_piece_eq_bot_of_lt (positiveEH k n i) (rouquierEH k n w) 1
        ((w.countP fun x => x.2 : ℕ) : ℤ)
        (fun p q hq => positiveEH_piece_eq_bot i p q (Or.inr hq)) (fun a b hb => ih a b hb) a b ?_
      simpa using hb

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of a word vanishes in
homological degrees below minus the number of inverse generators in the word. -/
theorem rouquierEH_piece_eq_bot_of_gt (w : List (Fin (n - 1) × Bool)) (a b : ℤ)
    (hb : b < -((w.countP fun x => !x.2 : ℕ) : ℤ)) : (rouquierEH k n w).piece a b = ⊥ := by
  induction w generalizing a b with
  | nil =>
    change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    simp only [List.countP_nil, Nat.cast_zero, neg_zero] at hb
    omega
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · refine BimoduleComplex.tensor_piece_eq_bot_of_gt (negativeEH k n i) (rouquierEH k n w) (-1)
        (-((w.countP fun x => !x.2 : ℕ) : ℤ))
        (fun p q hq => negativeEH_piece_eq_bot i p q (Or.inl hq)) (fun a b hb => ih a b hb) a b ?_
      simp only [List.countP_cons, Bool.not_false, if_true, Nat.cast_add, Nat.cast_one] at hb
      omega
    · refine BimoduleComplex.tensor_piece_eq_bot_of_gt (positiveEH k n i) (rouquierEH k n w) 0
        (-((w.countP fun x => !x.2 : ℕ) : ℤ))
        (fun p q hq => positiveEH_piece_eq_bot i p q (Or.inl hq)) (fun a b hb => ih a b hb) a b ?_
      simpa using hb

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of a word vanishes in
homological degrees above the number of inverse generators in the word. -/
theorem rouquierHM_piece_eq_bot_of_lt (w : List (Fin (n - 1) × Bool)) (a b : ℤ)
    (hb : ((w.countP fun x => !x.2 : ℕ) : ℤ) < b) : (rouquierHM k n w).piece a b = ⊥ := by
  induction w generalizing a b with
  | nil =>
    change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    simp only [List.countP_nil, Nat.cast_zero] at hb
    omega
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · refine BimoduleComplex.tensor_piece_eq_bot_of_lt (negativeHM k n i) (rouquierHM k n w) 1
        ((w.countP fun x => !x.2 : ℕ) : ℤ)
        (fun p q hq => negativeHM_piece_eq_bot i p q (Or.inr hq)) (fun a b hb => ih a b hb) a b ?_
      simp only [List.countP_cons, Bool.not_false, if_true, Nat.cast_add, Nat.cast_one] at hb
      omega
    · refine BimoduleComplex.tensor_piece_eq_bot_of_lt (positiveHM k n i) (rouquierHM k n w) 0
        ((w.countP fun x => !x.2 : ℕ) : ℤ)
        (fun p q hq => positiveHM_piece_eq_bot i p q (Or.inr hq)) (fun a b hb => ih a b hb) a b ?_
      simpa using hb

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of a word vanishes in
homological degrees below minus the number of generators in the word. -/
theorem rouquierHM_piece_eq_bot_of_gt (w : List (Fin (n - 1) × Bool)) (a b : ℤ)
    (hb : b < -((w.countP fun x => x.2 : ℕ) : ℤ)) : (rouquierHM k n w).piece a b = ⊥ := by
  induction w generalizing a b with
  | nil =>
    change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    simp only [List.countP_nil, Nat.cast_zero, neg_zero] at hb
    omega
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · refine BimoduleComplex.tensor_piece_eq_bot_of_gt (negativeHM k n i) (rouquierHM k n w) 0
        (-((w.countP fun x => x.2 : ℕ) : ℤ))
        (fun p q hq => negativeHM_piece_eq_bot i p q (Or.inl hq)) (fun a b hb => ih a b hb) a b ?_
      simpa using hb
    · refine BimoduleComplex.tensor_piece_eq_bot_of_gt (positiveHM k n i) (rouquierHM k n w) (-1)
        (-((w.countP fun x => x.2 : ℕ) : ℤ))
        (fun p q hq => positiveHM_piece_eq_bot i p q (Or.inl hq)) (fun a b hb => ih a b hb) a b ?_
      simp only [List.countP_cons, if_true, Nat.cast_add, Nat.cast_one] at hb
      omega

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of a generator is nonzero
in homological degree `1` and internal degree `-1`, where the copy of `R` sits. -/
theorem rouquierEH_true_piece_ne_bot [Nontrivial k] (i : Fin (n - 1)) :
    (rouquierEH k n [(i, true)]).piece (-1) 1 ≠ ⊥ := by
  intro h
  let x : (positiveEH k n i).carrier :=
    ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      (1 : MvPolynomial (Fin n) k))
  let u : (regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  let c : (positiveEH k n i).carrier →ₗ[k] k :=
    MvPolynomial.lcoeff k 0 ∘ₗ LinearMap.snd k
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)
  let c' : (regular k n).carrier →ₗ[k] k := MvPolynomial.lcoeff k 0
  have hx : x ∈ (positiveEH k n i).piece (-1) 1 := by
    rw [positiveEH_piece]
    refine ⟨zero_mem _, ?_⟩
    rw [if_pos rfl, neg_add_cancel]
    exact one_mem_polyPiece k n
  have hu : u ∈ (regular k n).piece 0 0 := by
    change u ∈ if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hmem := BimoduleComplex.mkQ_tmul_mem_piece (positiveEH k n i) (regular k n) hx hu
  rw [add_zero, add_zero] at hmem
  have hne := BimoduleComplex.mkQ_tmul_ne_zero (positiveEH k n i) (regular k n) c c'
    (fun j (m : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ×
        MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * m.2) = 0
      simp [MvPolynomial.coeff_X_mul'])
    (fun j (f : MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * f) = 0
      simp [MvPolynomial.coeff_X_mul'])
    x u (by
      change MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) *
        MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) ≠ 0
      simp)
  have h' : ((positiveEH k n i).tensor (regular k n)).piece (-1) 1 = ⊥ := h
  rw [h'] at hmem
  exact hne ((Submodule.mem_bot k).mp hmem)

/-- In the normalisation of Elias and Hogancamp the Rouquier complex of the inverse of a
generator is nonzero in homological degree `-1` and internal degree `1`, where the copy of `R`
sits. -/
theorem rouquierEH_false_piece_ne_bot [Nontrivial k] (i : Fin (n - 1)) :
    (rouquierEH k n [(i, false)]).piece 1 (-1) ≠ ⊥ := by
  intro h
  let x : (negativeEH k n i).carrier :=
    ((1 : MvPolynomial (Fin n) k),
      (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k))
  let u : (regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  let c : (negativeEH k n i).carrier →ₗ[k] k :=
    MvPolynomial.lcoeff k 0 ∘ₗ LinearMap.fst k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
  let c' : (regular k n).carrier →ₗ[k] k := MvPolynomial.lcoeff k 0
  have hx : x ∈ (negativeEH k n i).piece 1 (-1) := by
    rw [negativeEH_piece]
    refine ⟨?_, zero_mem _⟩
    rw [if_pos rfl, sub_self]
    exact one_mem_polyPiece k n
  have hu : u ∈ (regular k n).piece 0 0 := by
    change u ∈ if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hmem := BimoduleComplex.mkQ_tmul_mem_piece (negativeEH k n i) (regular k n) hx hu
  rw [add_zero, add_zero] at hmem
  have hne := BimoduleComplex.mkQ_tmul_ne_zero (negativeEH k n i) (regular k n) c c'
    (fun j (m : MvPolynomial (Fin n) k ×
        (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * m.1) = 0
      simp [MvPolynomial.coeff_X_mul'])
    (fun j (f : MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * f) = 0
      simp [MvPolynomial.coeff_X_mul'])
    x u (by
      change MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) *
        MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) ≠ 0
      simp)
  have h' : ((negativeEH k n i).tensor (regular k n)).piece 1 (-1) = ⊥ := h
  rw [h'] at hmem
  exact hne ((Submodule.mem_bot k).mp hmem)

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of a generator is nonzero
in homological degree `-1` and internal degree `0`, where `1 ⊗ 1` of `B_i(-1)` sits. -/
theorem rouquierHM_true_piece_ne_bot [Nontrivial k] (i : Fin (n - 1)) :
    (rouquierHM k n [(i, true)]).piece 0 (-1) ≠ ⊥ := by
  intro h
  let x : (positiveHM k n i).carrier :=
    ((1 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      (0 : MvPolynomial (Fin n) k))
  let u : (regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  let c : (positiveHM k n i).carrier →ₗ[k] k :=
    MvPolynomial.lcoeff k 0 ∘ₗ mulMap k n i ∘ₗ LinearMap.fst k
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)
  let c' : (regular k n).carrier →ₗ[k] k := MvPolynomial.lcoeff k 0
  have hx : x ∈ (positiveHM k n i).piece 0 (-1) := by
    rw [positiveHM_piece]
    refine ⟨?_, zero_mem _⟩
    rw [if_pos rfl]
    refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
    rw [sub_self]
    exact one_mem_polyPiece k n
  have hu : u ∈ (regular k n).piece 0 0 := by
    change u ∈ if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hmem := BimoduleComplex.mkQ_tmul_mem_piece (positiveHM k n i) (regular k n) hx hu
  rw [add_zero, add_zero] at hmem
  have hne := BimoduleComplex.mkQ_tmul_ne_zero (positiveHM k n i) (regular k n) c c'
    (fun j (m : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ×
        MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (mulMap k n i
        (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (MvPolynomial.X j : MvPolynomial (Fin n) k)) * m.1)) = 0
      rw [mulMap_mul, mulMap_tmul, one_mul]
      simp [MvPolynomial.coeff_X_mul'])
    (fun j (f : MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * f) = 0
      simp [MvPolynomial.coeff_X_mul'])
    x u (by
      change MvPolynomial.coeff 0 (mulMap k n i
        (1 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) *
        MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) ≠ 0
      rw [Algebra.TensorProduct.one_def, mulMap_tmul]
      simp)
  have h' : ((positiveHM k n i).tensor (regular k n)).piece 0 (-1) = ⊥ := h
  rw [h'] at hmem
  exact hne ((Submodule.mem_bot k).mp hmem)

/-- In the normalisation of Hogancamp and Mellit the Rouquier complex of the inverse of a
generator is nonzero in homological degree `1` and internal degree `-2`, where `1 ⊗ 1` of
`B_i(1)` sits. -/
theorem rouquierHM_false_piece_ne_bot [Nontrivial k] (i : Fin (n - 1)) :
    (rouquierHM k n [(i, false)]).piece (-2) 1 ≠ ⊥ := by
  intro h
  let x : (negativeHM k n i).carrier :=
    ((0 : MvPolynomial (Fin n) k),
      (1 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k))
  let u : (regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  let c : (negativeHM k n i).carrier →ₗ[k] k :=
    MvPolynomial.lcoeff k 0 ∘ₗ mulMap k n i ∘ₗ LinearMap.snd k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
  let c' : (regular k n).carrier →ₗ[k] k := MvPolynomial.lcoeff k 0
  have hx : x ∈ (negativeHM k n i).piece (-2) 1 := by
    rw [negativeHM_piece]
    refine ⟨zero_mem _, ?_⟩
    rw [if_pos rfl, neg_add_cancel]
    refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
    rw [sub_self]
    exact one_mem_polyPiece k n
  have hu : u ∈ (regular k n).piece 0 0 := by
    change u ∈ if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hmem := BimoduleComplex.mkQ_tmul_mem_piece (negativeHM k n i) (regular k n) hx hu
  rw [add_zero, add_zero] at hmem
  have hne := BimoduleComplex.mkQ_tmul_ne_zero (negativeHM k n i) (regular k n) c c'
    (fun j (m : MvPolynomial (Fin n) k ×
        (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) => by
      change MvPolynomial.coeff 0 (mulMap k n i
        (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
          (MvPolynomial.X j : MvPolynomial (Fin n) k)) * m.2)) = 0
      rw [mulMap_mul, mulMap_tmul, one_mul]
      simp [MvPolynomial.coeff_X_mul'])
    (fun j (f : MvPolynomial (Fin n) k) => by
      change MvPolynomial.coeff 0 (MvPolynomial.X j * f) = 0
      simp [MvPolynomial.coeff_X_mul'])
    x u (by
      change MvPolynomial.coeff 0 (mulMap k n i
        (1 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) *
        MvPolynomial.coeff 0 (1 : MvPolynomial (Fin n) k) ≠ 0
      rw [Algebra.TensorProduct.one_def, mulMap_tmul]
      simp)
  have h' : ((negativeHM k n i).tensor (regular k n)).piece (-2) 1 = ⊥ := h
  rw [h'] at hmem
  exact hne ((Submodule.mem_bot k).mp hmem)

/-! ### The complex `(A → B)` and the mapping cone of Mathlib -/

/-- The complex `(A → B)` is the mapping cone of Mathlib. In a fixed internal degree `a` the
cochain complex of modules over the ground ring with the parts `piece a b` of `(A → B)` is
isomorphic to `CochainComplex.mappingCone` of the morphism of cochain complexes that `f` gives
from the shift by `-1` of the parts of `A` to the parts of `B`. -/
theorem cone_strand_iso_mappingCone (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (a : ℤ) :
    Nonempty ((BimoduleComplex.cone A B f hf hd).strand a ≅
      CochainComplex.mappingCone (BimoduleComplex.strandConeMap A B f hf hd a)) :=
  ⟨BimoduleComplex.strandConeIso A B f hf hd a⟩

/-- The morphism of cochain complexes in `cone_strand_iso_mappingCone` is `f` on every part. -/
theorem cone_strandConeMap_f_apply (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (a i : ℤ)
    (m : A.piece a (i + -1)) :
    (BimoduleComplex.cone A B f hf hd).d ((m : A.carrier), (0 : B.carrier)) =
        (A.d m, f m) ∧
      Subtype.val (((BimoduleComplex.strandConeMap A B f hf hd a).f i).hom m) =
        f (Subtype.val m) :=
  ⟨by
    change (A.d (m : A.carrier), f (m : A.carrier) + B.d 0) = _
    rw [map_zero, add_zero], rfl⟩

/-! ### Invariance under the braid relations and the two normalisations -/

/-- Rouquier's theorem: in the normalisation of Elias and Hogancamp the Rouquier complexes of two
words that represent the same braid are homotopy equivalent, over any commutative ring. -/
theorem rouquierEH_homotopyEquivalent_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierEH k n w).HomotopyEquivalent (rouquierEH k n w') :=
  homotopyEquivalent_rouquierEH_of_mk_eq k n w w' h

/-- In the normalisation of Hogancamp and Mellit the Rouquier complexes of two words that
represent the same braid are homotopy equivalent, over any commutative ring. -/
theorem rouquierHM_homotopyEquivalent_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierHM k n w).HomotopyEquivalent (rouquierHM k n w') :=
  homotopyEquivalent_rouquierHM_of_mk_eq k n w w' h

/-- The Rouquier complex of a product of two words is the tensor product of their Rouquier
complexes, up to homotopy equivalence: `F(β β') = F(β) F(β')`. -/
theorem rouquierEH_append_homotopyEquivalent (w w' : List (Fin (n - 1) × Bool)) :
    (rouquierEH k n (w ++ w')).HomotopyEquivalent
      ((rouquierEH k n w).tensor (rouquierEH k n w')) := by
  refine BimoduleComplex.HtpyEquiv.homotopyEquivalent ?_
  induction w with
  | nil => exact (BimoduleComplex.HtpyEquiv.leftUnit (M := rouquierEH k n w')).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact ((BimoduleComplex.HtpyEquiv.refl (negativeEH k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := negativeEH k n i) (N := rouquierEH k n w)
          (P := rouquierEH k n w')).symm
    · exact ((BimoduleComplex.HtpyEquiv.refl (positiveEH k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := positiveEH k n i) (N := rouquierEH k n w)
          (P := rouquierEH k n w')).symm

/-- The same in the normalisation of Hogancamp and Mellit. -/
theorem rouquierHM_append_homotopyEquivalent (w w' : List (Fin (n - 1) × Bool)) :
    (rouquierHM k n (w ++ w')).HomotopyEquivalent
      ((rouquierHM k n w).tensor (rouquierHM k n w')) := by
  refine BimoduleComplex.HtpyEquiv.homotopyEquivalent ?_
  induction w with
  | nil => exact (BimoduleComplex.HtpyEquiv.leftUnit (M := rouquierHM k n w')).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact ((BimoduleComplex.HtpyEquiv.refl (negativeHM k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := negativeHM k n i) (N := rouquierHM k n w)
          (P := rouquierHM k n w')).symm
    · exact ((BimoduleComplex.HtpyEquiv.refl (positiveHM k n i)).tensor ih).trans
        (BimoduleComplex.HtpyEquiv.assoc (M := positiveHM k n i) (N := rouquierHM k n w)
          (P := rouquierHM k n w')).symm

/-- The complexes of a generator and of its inverse cancel up to homotopy: the Rouquier complex
of the word `σ_i σ_i⁻¹`, a tensor product of two two-term complexes, is homotopy equivalent to
`R`. -/
theorem rouquierEH_true_false_homotopyEquivalent (i : Fin (n - 1)) :
    (rouquierEH k n [(i, true), (i, false)]).HomotopyEquivalent (regular k n) :=
  homotopyEquivalent_rouquierEH_of_mk_eq k n [(i, true), (i, false)] []
    (congrArg (Braid.BraidGroup.mk n)
      (Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := i) (b := true))))

/-- The same cancellation in the normalisation of Hogancamp and Mellit. -/
theorem rouquierHM_false_true_homotopyEquivalent (i : Fin (n - 1)) :
    (rouquierHM k n [(i, false), (i, true)]).HomotopyEquivalent (regular k n) :=
  homotopyEquivalent_rouquierHM_of_mk_eq k n [(i, false), (i, true)] []
    (congrArg (Braid.BraidGroup.mk n)
      (Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := i) (b := false))))

/-- The two normalisations of the Rouquier complex of a word differ by a shift: the complex of
Hogancamp and Mellit is the complex of Elias and Hogancamp shifted by `(Q T⁻¹)^e`, where `e` is
the number of generators in the word minus the number of inverses of generators. -/
theorem rouquierHM_homotopyEquivalent_shift_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    (rouquierHM k n w).HomotopyEquivalent
      ((rouquierEH k n w).shift (w.map fun x => if x.2 then (1 : ℤ) else -1).sum
        (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
  (rouquierHM_htpyEquiv_shift_rouquierEH k n w).homotopyEquivalent

/-! ### The triply graded homology of one crossing -/

/-- Hogancamp and Mellit, (2.3): in their normalisation the triply graded homology of the braid
`σ_1` on two strands is that of the unknot, with no shift. It is free of rank one in the
tridegrees `Q^a A^j T^0` with `j = 0, 1` and `a + 2 j` even and nonnegative, and zero
elsewhere: the series `(1 + a) / (1 - q)` in `q = Q²`, `a = A Q⁻²`. -/
theorem finrank_HHH_rouquierHM_true [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 :=
  Crossing.finrank_HHH_rouquierHM_crossing k a j b

/-- Hogancamp and Mellit, (2.3): the triply graded homology of the braid `σ_1⁻¹` on two strands
is that of the unknot shifted by `Q⁻⁴ A T`. -/
theorem finrank_HHH_rouquierHM_false [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, false)]) a j b) =
      if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0 :=
  Crossing.finrank_HHH_rouquierHM_inverse_crossing k a j b

/-- **Hogancamp and Mellit, (2.3), for every braid word.** A new strand and a positive crossing with
it after the word leave the triply graded homology as it is, with no shift: the term `R` of the
crossing lies in homological degree zero. A negative crossing shifts the homology by `Q⁻⁴ A T`. -/
theorem nonempty_linearEquiv_HHH_rouquierHM_stabilisation (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    let w' := w.map fun x => ((⟨x.1, by omega⟩ : Fin (n + 1 - 1)), x.2)
    Nonempty (HHH (rouquierHM k (n + 1) (w' ++ [(⟨n - 1, by omega⟩, true)])) a j b ≃ₗ[k]
        HHH (rouquierHM k n w) a j b) ∧
      Nonempty (HHH (rouquierHM k (n + 1) (w' ++ [(⟨n - 1, by omega⟩, false)])) a j b ≃ₗ[k]
        HHH (rouquierHM k n w) (a + 4) (j - 1) (b - 1)) := by
  intro w'
  have h (x : Fin (n + 1 - 1) × Bool) :
      IsConj (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (w' ++ [x])))
        (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (x :: w'))) := by
    refine isConj_iff.2 ⟨Braid.BraidGroup.mk (n + 1) (FreeGroup.mk [x]), ?_⟩
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk,
      List.singleton_append, List.cons_append]
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_rouquierHM_of_isConj (k := k)
    (h (⟨n - 1, by omega⟩, true)) a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_rouquierHM_stabilisation_pos (k := k) n hn w a j b
  obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_rouquierHM_of_isConj (k := k)
    (h (⟨n - 1, by omega⟩, false)) a j b
  obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_rouquierHM_stabilisation_neg (k := k) n hn w a j b
  exact ⟨⟨e₁.trans e₂⟩, ⟨e₃.trans e₄⟩⟩

/-- The complexes of a generator and of its inverse are not homotopy equivalent: their triply
graded homologies differ in the tridegree `Q^0 A^0 T^0`. -/
theorem not_homotopyEquivalent_rouquierHM_true_false [Nontrivial k] :
    ¬ (rouquierHM k 2 [(0, true)]).HomotopyEquivalent (rouquierHM k 2 [(0, false)]) := by
  intro h
  have h0 := h.finrank_HHH_eq 0 0 0
  rw [finrank_HHH_rouquierHM_true, finrank_HHH_rouquierHM_false] at h0
  simp at h0

/-- The two normalisations give the same triply graded homology up to a shift, for every braid
word: the homology in the normalisation of Elias and Hogancamp in tridegree `(p, j, q)` has the
rank of the homology in the normalisation of Hogancamp and Mellit in tridegree
`(p + e, j, q - e)`, where `e` is the number of generators in the word minus the number of
inverses of generators. -/
theorem finrank_HHH_rouquierEH_eq_rouquierHM (w : List (Fin (n - 1) × Bool)) (p j q : ℤ) :
    Module.finrank k (HHH (rouquierEH k n w) p j q) =
      Module.finrank k
        (HHH (rouquierHM k n w) (p + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
          (q - (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
  Crossing.finrank_HHH_rouquierEH_eq k n w p j q

/-- In the normalisation of Elias and Hogancamp the triply graded homology of the braid `σ_1`
on two strands is that of the unknot shifted by `Q⁻¹ T`, and that of `σ_1⁻¹` is that of the
unknot shifted by `Q⁻³ A`: the classes have odd internal degree. -/
theorem finrank_HHH_rouquierEH_true_false [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 [(0, true)]) a j b) =
        (if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0) ∧
      Module.finrank k (HHH (rouquierEH k 2 [(0, false)]) a j b) =
        (if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0) :=
  ⟨Crossing.finrank_HHH_rouquierEH_crossing k a j b,
    Crossing.finrank_HHH_rouquierEH_inverse_crossing k a j b⟩

/-- Another word of the same braid: the Rouquier complex of the word `σ_1 σ_1 σ_1⁻¹` on two
strands, a tensor product of three two-term complexes, has the triply graded homology of the
crossing `σ_1`. -/
theorem finrank_HHH_rouquierHM_true_true_false [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true), (0, true), (0, false)]) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  have h : Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, false)]) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true)]) :=
    congrArg _ (Quot.sound
      (FreeGroup.Red.Step.not (L₁ := [((0 : Fin (2 - 1)), true)]) (L₂ := [])))
  rw [(homotopyEquivalent_rouquierHM_of_mk_eq k 2 _ _ h).finrank_HHH_eq,
    Crossing.finrank_HHH_rouquierHM_crossing]

end

/-! ### The theorems of the sources on two strands -/

/-- **Elias and Hogancamp, Theorem 1.6, on two strands.** For every braid word `w` of the full
twist `σ_1²` on two strands, whose closure is the Hopf link, the triply graded homology of the
Rouquier complex of `w` over `ℚ`, in the normalisation of Elias and Hogancamp, has in the
tridegree `Q^i A^j T^b` the dimension

* `1` for `b = 2`, `j = 0, 1` and `i` even with `i + 2 + 2 j ≥ 0`: the series `t (1 + a) / (1 - q)`
  in the variables `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²`;
* for `b = 0`, the coefficient of `q (1 + a)² / (1 - q)² + a (1 + a) / (1 - q)`;
* `0` for all other `b`: the homology lives in even homological degrees.

The sum of the three series is `f_00(q, a, t)`. -/
theorem finrank_HHH_rouquierEH_fullTwist_two (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) (i j b : ℤ) :
    Module.finrank ℚ (HHH (rouquierEH ℚ 2 w) i j b) =
      if b = 2 then
        if (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 + 2 * j ∧ Even i then 1 else 0
      else if b = 0 then
        (if 0 ≤ j ∧ 0 ≤ i - 2 + 2 * j ∧ Even i then
          Nat.choose 2 j.toNat * Nat.multichoose 2 ((i - 2 + 2 * j) / 2).toNat else 0) +
          if (j = 1 ∨ j = 2) ∧ 0 ≤ i + 2 * j ∧ Even i then 1 else 0
      else 0 := by
  rw [FullTwistTwo.finrank_HHH_rouquierEH ℚ w hw, Crossing.finrank_HHH_positiveHM,
    Crossing.finrank_HHH_negativeHM, HHH.finrank_regular_eq]
  simp only [true_and, Int.even_add, Int.even_sub]
  have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
  simp only [h2, iff_true]
  by_cases hb2 : b = 2
  · rw [if_pos hb2, if_pos hb2]
  · rw [if_neg hb2, if_neg hb2]
    by_cases hb0 : b = 0
    · rw [if_pos hb0, if_pos hb0]
      simp only [show i - 2 + 2 * j + 2 = i + 2 * j by ring]
    · rw [if_neg hb0, if_neg hb0]

/-- **Hogancamp and Mellit, Theorem 1.2, on two strands.** For every `n` and every braid word `w`
on two strands that represents the torus braid with `n` twists, whose closure is the torus link
`T(2, n)`, the triply graded homology of the Rouquier complex of `w` over `ℤ`, in the
normalisation of Hogancamp and Mellit, is in every tridegree a free `ℤ`-module of finite rank, and
its rank in the tridegree `Q^i A^j T^b` is the coefficient of that monomial in the expansion of
`p(00, 0ⁿ)`. -/
theorem finrank_HHH_rouquierHM_torusBraid_two (n : ℕ) (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.torusBraid 2 n) (i j b : ℤ) :
    Module.Free ℤ (HHH (rouquierHM ℤ 2 w) i j b) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ 2 w) i j b) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ 2 w) i j b) : ℚ) =
        HogancampMellit.expansionCoeff
          (HogancampMellit.poly [false, false] (List.replicate n false)) i j b :=
  (TwoStrand.finrank_HHH_rouquierHM_torusBraid_two n w hw).1 i j b

end RouquierSanity

end Soergel
