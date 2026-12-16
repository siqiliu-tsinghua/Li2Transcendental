# Li2Transcendental 开发约定

- 先看 `git status --short`，保留已有修改。使用 LF，不添加脚本。
- 正式证明放在 `Li2Project/`，算例和审计放在 `LocalLi2/`。命题以 [Statements.lean](Li2Project/Statements.lean) 为准。显式列出额外假设，保持 T4 的两条证明相互独立。
- 禁用 `sorry`、`admit`、新增公理、`native_decide`、绕过内核的证明和 `ComparatorChallenges`。用 `#print axioms` 检查主要定理，只允许 `propext`、`Classical.choice`、`Quot.sound`。
- 按 [README](README-cn.md#构建与测试) 使用锁定的工具链和依赖，保持上游原样，不混用编译产物。只构建相关目标。
- 提交前检查工作区和暂存区差异。按阶段提交，沿用 Git 用户配置。依赖、缓存和日志留在 `.lake/`。
