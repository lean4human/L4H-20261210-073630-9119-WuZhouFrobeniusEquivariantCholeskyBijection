-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.QuadraticForms.FrobeniusCholeskyResult

open D5.S3.QuadraticForms.FrobeniusCholeskyRecipes

private def toWuZhouRecipe {n : ℕ} : Recipe n → WuZhouCholeskyRecipe n
  | .zero => .zero
  | .one => .one
  | .entry i j => .entry i j
  | .add a b => .add (toWuZhouRecipe a) (toWuZhouRecipe b)
  | .mul a b => .mul (toWuZhouRecipe a) (toWuZhouRecipe b)
  | .inv a => .inv (toWuZhouRecipe a)
  | .iteZero a b c => .iteZero (toWuZhouRecipe a) (toWuZhouRecipe b) (toWuZhouRecipe c)

private theorem toWuZhouRecipe_eval {n : ℕ} {F : Type} [Field F] [DecidableEq F]
    (X : Matrix (Fin n) (Fin n) F) (r : Recipe n) :
    (toWuZhouRecipe r).eval X = r.eval X := by
  induction r <;> simp only [toWuZhouRecipe, WuZhouCholeskyRecipe.eval, Recipe.eval, *]

theorem wishpool_solution : wishpool_target_prop := by
  intro e he n
  obtain ⟨p, hp⟩ := D5.S3.QuadraticForms.FrobeniusCholeskyResult.result e he n
  refine ⟨p.map toWuZhouRecipe, ?_⟩
  intro F instField instFintype instDecidableEq instCharP hcard
  have eval_map (X : Matrix (Fin n) (Fin n) F) :
      (p.map toWuZhouRecipe).map (WuZhouCholeskyRecipe.eval X) =
        p.map (Recipe.eval X) := by
    ext i j
    exact toWuZhouRecipe_eval X (p i j)
  simpa only [eval_map, WuZhouSquareZeroFiber, WuZhouGramZeroFiber, B, C]
    using hp F hcard
