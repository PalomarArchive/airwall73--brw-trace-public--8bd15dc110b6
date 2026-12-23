# Dec23 交接说明

本次工作只准备本地公开候选快照。没有创建远端、推送、调整可见性、提交表单或代作者确认授权。后续合入的证明和论文变动须在新快照上重新验证。

## 登记对象

| 项目 | 候选值 |
| --- | --- |
| 稿本 | [2026 年 12 月 23 日修订的未发表原稿](paper/critical_brw_merged-Dec23.pdf)，启用的第 1 至 8 节 |
| Lean 工程目录 | `lean` |
| Comparator 路径 | `lean/comparator.json` |
| 元数据路径 | `lean/formalization.yaml` |
| 比较目标 | `BRW.main_merged` 和 `BRW.flow_merged`，均在 [Solution](lean/Solution.lean) |
| 根许可证 | [CC BY 4.0](LICENSE)，机器标识 `CC-BY-4.0` |
| 登记版本 | 由主控在最终同步和验收后选定独立快照的完整 40 位提交号 |

两条声明对应论文第 2 页定理 1.1 和第 3 页定理 1.2。逐条证据覆盖更广，见[正文编号](docs/MERGED-INVENTORY.md)和[核对表](docs/MERGED-MAP.md)。停用附录、旧稿编号和一至四维的分类不在本次目标内。

## 需要由作者决定的事项

1. 核对形式化署名与责任。论文题名、五位作者和次序来自合并稿。当前按任务要求将论文作者列入 `project.authors`，用第一作者 Tianyi Bai 作为拟负责维护者。论文署名本身不能证明每人同意承担形式化责任。请核实名单、提交者身份或批准关系，保留 `sources[].authors` 的论文署名。
2. 确认未发表稿、TeX、PDF、其中的联系信息、图表及原创 Lean 代码可以随候选仓库按指定许可公开。两组附带源码继续沿用各自的 Apache 2.0 许可，LatticeProb 另有上游 NOTICE。请核对归属和许可范围。
3. 核对 [自动化说明](lean/formalization.yaml)。已披露 Codex 参与证明、核对、迁移和脚本编写。早期各阶段的模型版本、时长和费用没有完整可核实记录。若作者持有可靠记录，请据实补齐。当前 `review.status` 为 `unchecked`，没有声明独立人工审阅、作者验收、发表、优先权或 Palomar 认可。
4. 重点审阅[独立题面](lean/Challenge.lean)。核对有限正方差、带标记的尺寸偏置脊柱、仅保留走过的无向键、严格正时刻返回、五维随机单位流、平均能量和电阻。原构造允许辅助随机性。公开表述使用只看观测键的投影，明确给出可测性。逐条核对表中的条件性辅助引理、历史复用和分步论证仍需对照正文判断。

## 最终同步与复验

* 仅接收主控另行提供的最终导出。逐文件检查差异，保留原证明、模块头、公开依赖及私有名称的必要访问。合入 `MergedMain` 时保留 `BRW.Construction` 下的原证明，并核对两个对外同名声明。不要将两个独立题面占位符引入解答。
* 若正文变化，先复核 TeX 的启用范围、PDF 页码与稿本标识，再更新 `docs/MERGED-MAP.md`。运行 `python -X utf8 lean/tools/merged_scope.py --sync` 检查清单，按核准后的输出更新 `evidence/scope.tsv`。如计数或附录条件变动，先核对脚本中的稿本约束。
* 同步证明入口、路线和逐条表后，执行 `python -X utf8 lean/tools/merged_audit.py --sync`。逐项审阅差异，包括老的检查是否仍保留。若原稿证明变化，应以主控提供的同版迁移前导出重做 `port_check.py --baseline COMMIT` 对照。仅用 `--write NEW_FILE` 在比对通过后生成新摘要。
* 参照[验证步骤](docs/VERIFICATION-MERGED.md)重跑串行 Lean、Lake、独立导出及内核检查。全部耗资源步骤依次执行。工作机上应持续监控全系统内存，给其他任务留出余量。编译失败要修复并重跑受影响的导入闭包。
* 更新对应的源码摘要、逐条签名、审计统计、README、元数据和交接状态。复验仅对绑定的输入有效。保留本地原始日志，公开树只收录与当前输入一致的选取记录。在干净的提交树上重新核对文档链接、文件规模和依赖。

## 公开快照与外部检查

暂存仓库的历史包含旧稿及历次核验材料。只交付经过检查的当前文件树。若最终同步改变了它，可在本地用 Git 的 `commit-tree` 为验收后的树建立一个**无父提交的新分支**，保留已有分支和提交不动。下面的 PowerShell 命令只生成本地快照，分支名应选用未占用的名称。

```powershell
$tree = git rev-parse 'HEAD^{tree}'
$snapshot = git commit-tree $tree -m '整理合并稿、Lean 证明和核对证据，生成公开候选快照'
git branch --no-track palomar-candidate-new $snapshot
git rev-list --count $snapshot
git diff --exit-code HEAD $snapshot --
python -X utf8 lean/tools/preflight.py $snapshot
```

提交数应为 1，树差异应为空。另在独立干净检出上复查证据。请勿把暂存历史、所有分支、工作目录里的忽略项、依赖缓存或本地原始日志整体发布。后续外部操作由主控和作者另行批准。

规则核对以 [Palomar 提交页](https://palomar-registry.org/how-to-submit)、[贡献规则](https://github.com/PalomarRegistry/PalomarPolicy/blob/47eb9e891fe247d781b4a554a10f2160c7e6845a/CONTRIBUTING.md)、[模板](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6)和[验证器](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a)为准。当前选择 `leanprover/lean4:v4.35.0-rc2` 以匹配钉死的 Mathlib。该版本恰好是核对时的[最低版本](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/toolchains.json)。最终提交前重新核对最低版本和 Verso 渲染支持窗口。

Palomar 仍须自行执行来源与依赖认证、许可证识别、隔离编译和比较、独立内核复验、页面渲染和内容评审。若服务器要求复查资源限制、旧工具链渲染或来源一致性，按实际报告处理。是否公开、是否提交以及是否同意登记均留给有权作决定的人。
