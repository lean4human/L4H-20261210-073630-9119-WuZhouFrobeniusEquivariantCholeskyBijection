import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank

/-- Finite arithmetic expressions in the entries of an input matrix. -/
inductive WuZhouCholeskyRecipe (n : ℕ) : Type
  | zero : WuZhouCholeskyRecipe n
  | one : WuZhouCholeskyRecipe n
  | entry : Fin n → Fin n → WuZhouCholeskyRecipe n
  | add : WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n
  | mul : WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n
  | inv : WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n
  | iteZero :
      WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n →
        WuZhouCholeskyRecipe n → WuZhouCholeskyRecipe n

def WuZhouCholeskyRecipe.eval {n : ℕ} {F : Type} [Field F] [DecidableEq F]
    (X : Matrix (Fin n) (Fin n) F) : WuZhouCholeskyRecipe n → F
  | .zero => 0
  | .one => 1
  | .entry i j => X i j
  | .add a b => a.eval X + b.eval X
  | .mul a b => a.eval X * b.eval X
  | .inv a => (a.eval X)⁻¹
  | .iteZero a b c => if a.eval X = 0 then b.eval X else c.eval X

def WuZhouSquareZeroFiber (F : Type) [Field F] (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {X | X.IsUpperTriangular ∧ X * X = 0}

def WuZhouGramZeroFiber (F : Type) [Field F] (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {U | U.IsUpperTriangular ∧ U.transpose * U = 0}

def wishpool_target_prop : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∀ n : ℕ,
    ∃ p : Matrix (Fin n) (Fin n) (WuZhouCholeskyRecipe n),
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
        Fintype.card F = 2 ^ e →
          Set.BijOn (fun X => p.map (WuZhouCholeskyRecipe.eval X))
              (WuZhouSquareZeroFiber F n) (WuZhouGramZeroFiber F n) ∧
          (∀ X : Matrix (Fin n) (Fin n) F,
            X ∈ WuZhouSquareZeroFiber F n →
              (p.map (WuZhouCholeskyRecipe.eval X)).rank = X.rank) ∧
          (∀ X : Matrix (Fin n) (Fin n) F,
            X ∈ WuZhouSquareZeroFiber F n →
              p.map (WuZhouCholeskyRecipe.eval (X.map (frobenius F 2))) =
                (p.map (WuZhouCholeskyRecipe.eval X)).map (frobenius F 2))
