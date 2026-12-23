import Canon.RepresentationTheory.Categorification.KLR.GradedInd

noncomputable section

open CategoryTheory TensorProduct QuiverHecke

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' : I →₀ ℕ}

namespace GradedKlrModule

variable (M : G.GradedKlrModule.{v} k ν) (N : G.GradedKlrModule.{v} k ν')

/-- The action `a ↦ a ⊗ 1` of `R(ν)` on `M ⊗[k] N`: `a` acts on the left factor only.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`; the action is not printed there: the library's reading).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxActL : G.KlrHull k ν.degree →ₐ[k] Module.End k (M.carrier ⊗[k] N.carrier) :=
  (Module.End.rTensorAlgHom k M.carrier N.carrier).comp (Algebra.lsmul k k M.carrier)

/-- The action `b ↦ 1 ⊗ b` of `R(ν′)` on `M ⊗[k] N`: `b` acts on the right factor only.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`; the action is not printed there: the library's reading).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxActR : G.KlrHull k ν'.degree →ₐ[k] Module.End k (M.carrier ⊗[k] N.carrier) :=
  (Module.End.lTensorAlgHom k N.carrier M.carrier).comp (Algebra.lsmul k k N.carrier)

/-- On a pure tensor the left action is `a (m ⊗ n) = am ⊗ n`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxActL_tmul (a : G.KlrHull k ν.degree) (m : M.carrier) (n : N.carrier) :
    boxActL M N a (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] n := by
  show LinearMap.rTensor N.carrier (Algebra.lsmul k k M.carrier a) (m ⊗ₜ[k] n) = _
  rw [LinearMap.rTensor_tmul]; rfl

/-- On a pure tensor the right action is `b (m ⊗ n) = m ⊗ bn`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxActR_tmul (b : G.KlrHull k ν'.degree) (m : M.carrier) (n : N.carrier) :
    boxActR M N b (m ⊗ₜ[k] n) = m ⊗ₜ[k] (b • n) := by
  show LinearMap.lTensor M.carrier (Algebra.lsmul k k N.carrier b) (m ⊗ₜ[k] n) = _
  rw [LinearMap.lTensor_tmul]; rfl

/-- The two actions commute, with no sign.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxAct_commute (a : G.KlrHull k ν.degree) (b : G.KlrHull k ν'.degree) :
    Commute (boxActL M N a) (boxActR M N b) := by
  show _ = _
  refine TensorProduct.ext' fun m n => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, boxActR_tmul, boxActL_tmul, boxActL_tmul,
    boxActR_tmul]

/-- The action of `R(ν) ⊗ R(ν′)` on `M ⊗[k] N`: `(a ⊗ b)(m ⊗ n) = am ⊗ bn`, unsigned.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`), and §3.1, pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxAct : G.KlrPairHull k ν ν' →ₐ[k] Module.End k (M.carrier ⊗[k] N.carrier) :=
  Algebra.TensorProduct.lift (boxActL M N) (boxActR M N) (boxAct_commute M N)

/-- The part of degree `d` of `M ⊠ N`: the span of the images of the `M_a ⊗ N_b`, `a + b = d`
(the total degree; the convention is not printed on the pages).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxGrading (d : ℤ) : Submodule k (M.carrier ⊗[k] N.carrier) :=
  ⨆ (p : ℤ × ℤ) (_ : p.1 + p.2 = d),
    LinearMap.range (TensorProduct.mapIncl (M.grading p.1) (N.grading p.2))

/-- `a ⊗ 1` acts as `boxActL a`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxAct_tmul_one (a : G.KlrHull k ν.degree) : boxAct M N (a ⊗ₜ[k] 1) = boxActL M N a := by
  rw [boxAct, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- `1 ⊗ b` acts as `boxActR b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxAct_one_tmul (b : G.KlrHull k ν'.degree) : boxAct M N (1 ⊗ₜ[k] b) = boxActR M N b := by
  rw [boxAct, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- `m ∈ M_a`, `n ∈ N_b`, `a + b = d` give `m ⊗ n` in the part of degree `d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem tmul_mem_boxGrading {a b d : ℤ} (h : a + b = d) {m : M.carrier} {n : N.carrier}
    (hm : m ∈ M.grading a) (hn : n ∈ N.grading b) :
    (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ boxGrading M N d :=
  Submodule.mem_iSup_of_mem (a, b) (Submodule.mem_iSup_of_mem h ⟨⟨m, hm⟩ ⊗ₜ ⟨n, hn⟩, rfl⟩)

/-- A linear map that moves every `m ⊗ n`, `m ∈ M_a`, `n ∈ N_b`, into degree `a + b + e` moves
the whole part of degree `d` into degree `d + e`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxGrading_le_comap (f : Module.End k (M.carrier ⊗[k] N.carrier)) (e : ℤ)
    (hf : ∀ (a b : ℤ) (m : M.carrier) (n : N.carrier), m ∈ M.grading a → n ∈ N.grading b →
      f (m ⊗ₜ[k] n) ∈ boxGrading M N (a + b + e)) (d : ℤ) :
    boxGrading M N d ≤ (boxGrading M N (d + e)).comap f := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    have := hf p.1 p.2 m.1 n.1 m.2 n.2
    rw [hp] at this
    exact this
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Each generator of `R(ν)`, acting on the left, raises degrees by its own degree.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxActL_mem (g : Gen I ν.degree) (d : ℤ) (x : M.carrier ⊗[k] N.carrier)
    (hx : x ∈ boxGrading M N d) :
    boxActL M N (Hull.gen _ _ ∅ g) x ∈ boxGrading M N (d + G.klrDegree g) := by
  refine boxGrading_le_comap M N _ _ (fun a b m n hm hn => ?_) d hx
  rw [boxActL_tmul]
  exact tmul_mem_boxGrading M N (by ring) (M.gen_smul_mem g a m hm) hn

/-- Each generator of `R(ν′)`, acting on the right, raises degrees by its own degree.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxActR_mem (g : Gen I ν'.degree) (d : ℤ) (x : M.carrier ⊗[k] N.carrier)
    (hx : x ∈ boxGrading M N d) :
    boxActR M N (Hull.gen _ _ ∅ g) x ∈ boxGrading M N (d + G.klrDegree g) := by
  refine boxGrading_le_comap M N _ _ (fun a b m n hm hn => ?_) d hx
  rw [boxActR_tmul]
  exact tmul_mem_boxGrading M N (by ring) hm (N.gen_smul_mem g b n hn)

/-- `1_ν ⊗ 1_ν′` acts as the identity.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxAct_unit (x : M.carrier ⊗[k] N.carrier) :
    boxAct M N (G.klrUnit k ν ⊗ₜ[k] G.klrUnit k ν') x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul m n =>
    rw [boxAct, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, boxActR_tmul, boxActL_tmul,
      M.klrUnit_smul, N.klrUnit_smul]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The projection of `M ⊗[k] N` onto its part of degree `d`:
`m ⊗ n ↦ Σ_a m_a ⊗ n_{d-a}`, built from the decompositions of `M` and `N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (the grading of `M ⊗ N` is not printed: the library's reading).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProj (d : ℤ) : Module.End k (M.carrier ⊗[k] N.carrier) :=
  TensorProduct.lift <|
    (DirectSum.toModule k ℤ (N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier) fun a =>
      ((TensorProduct.mk k M.carrier N.carrier).comp (M.grading a).subtype).compl₂
        ((N.grading (d - a)).subtype ∘ₗ DirectSum.component k ℤ (fun b => N.grading b) (d - a) ∘ₗ
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap N.grading)
            N.isInternal).symm.toLinearMap)) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grading) M.isInternal).symm.toLinearMap

/-- On `m ⊗ n`, `m ∈ M_a`, `n ∈ N_b`, the projection onto degree `d` is `m ⊗ n` if
`a + b = d` and `0` otherwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProj_tmul (d : ℤ) {a b : ℤ} {m : M.carrier} {n : N.carrier}
    (hm : m ∈ M.grading a) (hn : n ∈ N.grading b) :
    boxProj M N d (m ⊗ₜ[k] n) = if a + b = d then m ⊗ₜ[k] n else 0 := by
  have hM : (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grading) M.isInternal).symm m =
      DirectSum.of (fun a => M.grading a) a ⟨m, hm⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    show m = DirectSum.coeLinearMap M.grading _
    rw [DirectSum.coeLinearMap_of]
  rw [boxProj, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, hM,
    ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← DirectSum.apply_eq_component]
  split_ifs with h
  · rw [show d - a = b by omega, N.isInternal.ofBijective_coeLinearMap_of_mem hn]
    rfl
  · rw [N.isInternal.ofBijective_coeLinearMap_of_mem_ne (show b ≠ d - a by omega) hn]
    simp

/-- Two linear maps that agree on every `m ⊗ n`, `m ∈ M_a`, `n ∈ N_b`, `a + b = d`, agree on
the whole part of degree `d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxGrading_le_eqLocus (d : ℤ) (f g : Module.End k (M.carrier ⊗[k] N.carrier))
    (hfg : ∀ (a b : ℤ) (m : M.carrier) (n : N.carrier), m ∈ M.grading a → n ∈ N.grading b →
      a + b = d → f (m ⊗ₜ[k] n) = g (m ⊗ₜ[k] n)) :
    boxGrading M N d ≤ LinearMap.eqLocus f g := by
  refine iSup_le fun p => iSup_le fun hp => ?_
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul m n => exact hfg p.1 p.2 m.1 n.1 m.2 n.2 hp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **The grading of `M ⊠ N` is internal**: `M ⊗[k] N = ⊕_d (M ⊠ N)_d`, over any commutative
ring `k` (the graded pieces are direct summands; no field and no finiteness are needed).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N` as a graded module; the grading is not printed there).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxGrading_isInternal : DirectSum.IsInternal (boxGrading M N) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have h1 : boxProj M N d x = x := by
      refine (boxGrading_le_eqLocus M N d (boxProj M N d) LinearMap.id
        (fun a b m n hm hn hab => ?_)) hx
      rw [boxProj_tmul M N d hm hn, if_pos hab]; rfl
    have h0 : boxProj M N d x = 0 := by
      refine (iSup₂_le fun e he => boxGrading_le_eqLocus M N e (boxProj M N d) 0
        (fun a b m n hm hn hab => ?_) : (⨆ e, ⨆ (_ : e ≠ d), boxGrading M N e) ≤ _) hx'
      rw [boxProj_tmul M N d hm hn, if_neg (by omega)]; rfl
    rw [← h1, h0]
  · rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul m n =>
      have hm : m ∈ ⨆ a, M.grading a := M.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      have hn : n ∈ ⨆ b, N.grading b := N.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      induction hm using Submodule.iSup_induction' with
      | mem a m hm =>
        induction hn using Submodule.iSup_induction' with
        | mem b n hn => exact Submodule.mem_iSup_of_mem (a + b) (tmul_mem_boxGrading M N rfl hm hn)
        | zero => rw [tmul_zero]; exact Submodule.zero_mem _
        | add n n' _ _ h h' => rw [tmul_add]; exact add_mem h h'
      | zero => rw [zero_tmul]; exact Submodule.zero_mem _
      | add m m' _ _ h h' => rw [add_tmul]; exact add_mem h h'
    | add x y hx hy => exact add_mem hx hy

/-- The exterior tensor product `M ⊠ N ∈ R(ν)⊗R(ν′)-mod` of `M ∈ R(ν)-mod`, `N ∈ R(ν′)-mod`:
the carrier `M ⊗[k] N`, the unsigned action `(a ⊗ b)(m ⊗ n) = am ⊗ bn`, the total-degree
grading. The pages print no definition of `M ⊗ N`; `⊠` is the library's name; `k` is any
commutative ring (the print's `k` is a field); no finiteness is asked.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`), and pdf p. 33 (`P_i ⊗ P_j`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProd : G.GradedKlrPairModule.{v} k ν ν' :=
  letI : Module (G.KlrPairHull k ν ν') (M.carrier ⊗[k] N.carrier) :=
    Module.compHom _ (boxAct M N).toRingHom
  { carrier := M.carrier ⊗[k] N.carrier
    instModule := this
    instModuleK := inferInstance
    instTower := ⟨fun c x y => by
      show boxAct M N (c • x) y = c • boxAct M N x y
      rw [map_smul]; rfl⟩
    grading := boxGrading M N
    isInternal := boxGrading_isInternal M N
    genL_smul_mem g d x hx := by
      show boxAct M N _ x ∈ _
      rw [boxAct_tmul_one]; exact boxActL_mem M N g d x hx
    genR_smul_mem g d x hx := by
      show boxAct M N _ x ∈ _
      rw [boxAct_one_tmul]; exact boxActR_mem M N g d x hx
    unit_smul := boxAct_unit M N }

/-- In `M ⊠ N`, `(a ⊗ b) • (m ⊗ n) = am ⊗ bn`, with no sign.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProd_smul_tmul (a : G.KlrHull k ν.degree) (b : G.KlrHull k ν'.degree)
    (m : M.carrier) (n : N.carrier) :
    (show (boxProd M N).carrier from (a ⊗ₜ[k] b) • (show (boxProd M N).carrier from m ⊗ₜ[k] n)) =
      (a • m) ⊗ₜ[k] (b • n) := by
  show boxAct M N (a ⊗ₜ b) (m ⊗ₜ n) = _
  rw [boxAct, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, boxActR_tmul, boxActL_tmul]

/-- Degrees add in `M ⊠ N`: `m ∈ M_a`, `n ∈ N_b` give `m ⊗ n ∈ (M ⊠ N)_{a+b}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem tmul_mem_boxProd_grading {a b : ℤ} {m : M.carrier} {n : N.carrier}
    (hm : m ∈ M.grading a) (hn : n ∈ N.grading b) :
    (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ (boxProd M N).grading (a + b) := by
  show _ ∈ boxGrading M N (a + b)
  refine Submodule.mem_iSup_of_mem (a, b) (Submodule.mem_iSup_of_mem rfl ?_)
  exact ⟨⟨m, hm⟩ ⊗ₜ ⟨n, hn⟩, by simp⟩

/-- The carrier of `M ⊠ N` is `M ⊗[k] N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProd_carrier : (boxProd M N).carrier = (M.carrier ⊗[k] N.carrier) := rfl

end GradedKlrModule

end SimpleGraph
