import Canon.Skein.Teichmuller.Higher.Coordinates
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Permutation


noncomputable section
universe u
open Matrix

abbrev Module.ProjectiveBasis (ι K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Type _ :=
  MulAction.orbitRel.Quotient Kˣ (Module.Basis ι K V)
instance Module.ProjectiveBasis.instMulAction {ι K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] : MulAction (V ≃ₗ[K] V) (Module.ProjectiveBasis ι K V) where
  smul g := Quotient.map' (g • ·) fun b b' ⟨c, hc⟩ => ⟨c, by
    rw [← hc]
    exact DFunLike.ext _ _ fun i => (g.toLinearMap.map_smul_of_tower c (b' i)).symm⟩
  one_smul := Quotient.ind' fun b => congrArg Quotient.mk'' (one_smul _ b)
  mul_smul g h := Quotient.ind' fun b => congrArg Quotient.mk'' (mul_smul g h b)

namespace HigherTeichmuller
variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

@[ext] structure Snake (n : ℕ) where
  corner : Fin 3
  vertex : Fin (n + 1) → Fin 3 → ℕ
  turn : Fin n → Fin 3
  vertex_zero : vertex 0 = Pi.single corner n
  turn_ne (k : Fin n) : turn k ≠ corner
  vertex_succ (k : Fin n) :
    vertex k.succ + Pi.single corner 1 = vertex k.castSucc + Pi.single (turn k) 1
def GreyTriangle (n : ℕ) : Type := {t : Fin 3 → ℕ // ∑ i, t i + 1 = n}
def GreyTriangle.vertex (t : GreyTriangle n) (i : Fin 3) : Fin 3 → ℕ := t.1 + Pi.single i 1
def WhiteTriangle (n : ℕ) : Type := {t : Fin 3 → ℕ // ∑ i, t i = n + 1 ∧ ∀ i, t i ≠ 0}
def WhiteTriangle.vertex (t : WhiteTriangle n) (i : Fin 3) : Fin 3 → ℕ := t.1 - Pi.single i 1
variable (K) in
def snakeLine (x : Fin 3 → Fin (n + 1) → V) (a : Fin 3 → ℕ) : Submodule K V :=
  ⨅ i, Submodule.span K (x i '' {j | (j : ℕ) + a i ≤ n})
variable (K) in
open scoped Classical in
def greySideFrame (t : Fin 3 → ℕ) (x : Fin 3 → Fin (n + 1) → V) (i j : Fin 3) (v : V) :
    Fin 2 → V :=
  let σ : K := if j = i + 2 then -1 else 1
  ![v, if h : ∃ w ∈ snakeLine K x (t + Pi.single j 1),
      v + σ • w ∈ snakeLine K x (t + Pi.single (-(i + j)) 1)
    then h.choose else 0]
variable (K) in
def Snake.frame (s : Snake n) (x : Fin 3 → Fin (n + 1) → V) (v₁ : V) : Fin (n + 1) → V :=
  Fin.induction (motive := fun _ => V) v₁ fun k v =>
    greySideFrame K (s.vertex k.castSucc - Pi.single s.corner 1) x s.corner (s.turn k) v 1
def Snake.projectiveBasis (s : Snake n) (x : Fin 3 → Fin (n + 1) → V) (v₁ : V)
    (_hv₁ : v₁ ∈ snakeLine K x (s.vertex 0)) (hli : LinearIndependent K (s.frame K x v₁))
    (hsp : ⊤ ≤ Submodule.span K (Set.range (s.frame K x v₁))) :
    Module.ProjectiveBasis (Fin (n + 1)) K V :=
  Quotient.mk'' (Module.Basis.mk hli hsp)
def Snake.IsElementaryMove (s s' : Snake n) : Prop :=
  s.corner = s'.corner ∧
    ((∃ k : Fin n, (k : ℕ) + 1 = n ∧ s.turn k ≠ s'.turn k ∧ ∀ l ≠ k, s.turn l = s'.turn l) ∨
      ∃ k l : Fin n, (l : ℕ) = k + 1 ∧ s.turn k ≠ s.turn l ∧ s'.turn k = s.turn l ∧
        s'.turn l = s.turn k ∧ ∀ r, r ≠ k → r ≠ l → s.turn r = s'.turn r)
def rootEmbedding (i : Fin n) :
    SpecialLinearGroup (Fin 2) K →* GeneralLinearGroup (Fin (n + 1)) K :=
  let p : Fin 2 → Fin (n + 1) := ![i.castSucc, i.succ]
  have hp : Function.Injective p := by
    intro b c h; fin_cases b <;> fin_cases c <;>
      simp_all only [p, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne', Fin.isValue]
  let ι : Matrix (Fin (n + 1)) (Fin 2) K :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix id p
  have hι (Y : Matrix (Fin 2) (Fin (n + 1)) K) : ιᵀ * (ι * Y) = Y := by
    rw [← Matrix.mul_assoc, transpose_submatrix, transpose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, submatrix_one p hp,
      Matrix.one_mul]
  MonoidHom.toHomUnits
    { toFun := fun g => 1 + ι * ((g : Matrix (Fin 2) (Fin 2) K) - 1) * ιᵀ
      map_one' := by simp only [SpecialLinearGroup.coe_one, sub_self, Matrix.mul_zero,
        Matrix.zero_mul, add_zero]
      map_mul' := fun g h => by
        have e : ((g * h : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) - 1 =
            (g - 1) + (h - 1) + (g - 1) * (h - 1) := by
          rw [SpecialLinearGroup.coe_mul]; noncomm_ring
        rw [e]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc, hι]
        abel }
def corootHom (i : Fin n) : Kˣ →* GeneralLinearGroup (Fin (n + 1)) K :=
  (Units.map (diagonalRingHom (Fin (n + 1)) K).toMonoidHom).comp <|
    MulEquiv.piUnits.symm.toMonoidHom.comp <|
      MonoidHom.pi fun j : Fin (n + 1) => if (j : ℕ) ≤ i then MonoidHom.id Kˣ else 1
def antidiagonalSign : GeneralLinearGroup (Fin (n + 1)) K :=
  (permMatrixHom (R := K)).toHomUnits Fin.revPerm *
    Units.map (diagonalRingHom (Fin (n + 1)) K).toMonoidHom
      (MulEquiv.piUnits.symm fun j => (-1) ^ (j : ℕ))
def edgeDiagonal (x : Fin n → Kˣ) : GeneralLinearGroup (Fin (n + 1)) K :=
  Units.map (diagonalRingHom (Fin (n + 1)) K).toMonoidHom
    (MulEquiv.piUnits.symm fun j => ∏ a ∈ Finset.univ.filter (fun a : Fin n => j ≤ a.castSucc), x a)
def snakeTransition (X : ℕ → ℕ → ℕ → Kˣ) : GeneralLinearGroup (Fin (n + 1)) K :=
  let F : ℕ → GeneralLinearGroup (Fin (n + 1)) K := fun i =>
    if h : i < n then rootEmbedding ⟨i, h⟩ (SpecialLinearGroup.lowerUnipotent 1) else 1
  let H : ℕ → Kˣ → GeneralLinearGroup (Fin (n + 1)) K := fun i t =>
    if h : i < n then corootHom ⟨i, h⟩ t else 1
  ((List.range n).reverse.map fun j =>
    ((List.range' j (n - 1 - j)).map fun i => H (i + 1) (X (n - 2 - i) (i - j) j) * F i).prod *
      F (n - 1)).prod
inductive DeltaKind
  | a
  | b
  | c
  deriving DecidableEq

end HigherTeichmuller

namespace TrivalentRibbonGraph
open HigherTeichmuller
variable {K : Type u} [Field K] {n : ℕ}

def deltaStep (Γ : TrivalentRibbonGraph) :
    Γ.Vertex × HexagonVertex → DeltaKind → Γ.Vertex × HexagonVertex
  | (v, ⟨(i, j), h⟩), .a => (v, ⟨(j, i), h.symm⟩)
  | (v, ⟨(i, j), h⟩), .c =>
    (v, ⟨(i, -(i + j)), (by decide : ∀ i j : Fin 3, i ≠ j → i ≠ -(i + j)) i j h⟩)
  | (v, ⟨(i, j), h⟩), .b =>
    let k := if j = i + 1 then i else j
    let c := k + (Γ.pair (v, k)).2 + 1
    ((Γ.pair (v, k)).1, ⟨(c - i, c - j), (sub_right_injective (b := c)).ne h⟩)
def IsDeltaPath (Γ : TrivalentRibbonGraph) (p : List ((Γ.Vertex × HexagonVertex) × DeltaKind)) :
    Prop :=
  p.IsChain fun e f => Γ.deltaStep e.1 e.2 = f.1
def deltaHolonomy (Γ : TrivalentRibbonGraph) {G : Type*} [Monoid G]
    (M : Γ.Vertex × HexagonVertex → DeltaKind → G)
    (p : List ((Γ.Vertex × HexagonVertex) × DeltaKind)) : G :=
  (p.map fun e => M e.1 e.2).reverse.prod
open scoped Classical in
def coordAt (Γ : TrivalentRibbonGraph) (X : Γ.indexSetJ (n + 1) → Kˣ) (v : Γ.Vertex)
    (t : Fin 3 → ℕ) : Kˣ :=
  if h : t ∈ innerTriples (n + 1) then
    if h' : Quot.mk (Γ.dualTriangulation.mGluing (n + 1)) (v, ⟨t, h⟩) ∈ Γ.indexSetJ (n + 1)
    then X ⟨_, h'⟩ else 1
  else 1
def deltaElement (Γ : TrivalentRibbonGraph) (X : Γ.indexSetJ (n + 1) → Kˣ) :
    Γ.Vertex × HexagonVertex → DeltaKind → GeneralLinearGroup (Fin (n + 1)) K
  | _, .a => antidiagonalSign
  | (v, ⟨(i, j), _⟩), .b =>
    let M := edgeDiagonal fun a : Fin n =>
      Γ.coordAt X v (Pi.single j ((a : ℕ) + 1) + Pi.single i (n - a))
    if j = i + 1 then M else M⁻¹
  | (v, ⟨(i, j), _⟩), .c =>
    let M := snakeTransition fun α β γ => Γ.coordAt X v
      (Pi.single i (α + 1) + Pi.single (i - 1) (β + 1) + Pi.single (i - 2) (γ + 1))
    if j = i - 1 then M else M⁻¹
def IsXChartValue (Γ : TrivalentRibbonGraph) (X : Γ.indexSetJ (n + 1) → Kˣ)
    (L : Γ.FramedModuli (ProjGenLinGroup (Fin (n + 1)) K)
      ((borelUpper (n + 1) K).map ProjGenLinGroup.mk)) : Prop :=
  let M := fun x κ => ProjGenLinGroup.mk (Γ.deltaElement X x κ)
  let κ := fun r : ℕ => if r % 2 = 0 then DeltaKind.a else DeltaKind.c
  let hex := fun (v : Γ.Vertex) (i j : Fin 3) =>
    (Nat.rec (motive := fun _ => (Γ.Vertex × HexagonVertex) × ProjGenLinGroup (Fin (n + 1)) K)
      ((v, ⟨(0, 1), by decide⟩), 1) (fun r p => (Γ.deltaStep p.1 (κ r), M p.1 (κ r) * p.2))
      (if j = i + 1 then 2 * (i : ℕ) else 2 * j + 1)).2
  ∃ L₀ : FlaggedLocalSystem (ProjGenLinGroup (Fin (n + 1)) K) Γ
      ((borelUpper (n + 1) K).map ProjGenLinGroup.mk) 1, Quotient.mk'' L₀ = L ∧
    (∀ h, Γ.pair h ≠ h → L₀.conn.transport h =
      (hex (Γ.pair h).1 ((Γ.pair h).2 + 1) (Γ.pair h).2)⁻¹ *
        M (h.1, ⟨(h.2, h.2 + 1), (by decide : ∀ k : Fin 3, k ≠ k + 1) h.2⟩) .b *
          hex h.1 h.2 (h.2 + 1)) ∧
    ∀ c, L₀.flag c = ((hex c.1 (c.2 + 1) (c.2 + 2))⁻¹ * ProjGenLinGroup.mk antidiagonalSign) •
      ((1 : ProjGenLinGroup (Fin (n + 1)) K) :
        ProjGenLinGroup (Fin (n + 1)) K ⧸ (borelUpper (n + 1) K).map ProjGenLinGroup.mk)

end TrivalentRibbonGraph
