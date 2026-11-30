pub const PF_SUSPEND_TASK: i32 = PF_SUSPEND_TASK_UINT as _;
const PF_SUSPEND_TASK_UINT: u32 = 0x80000000;
static S: u8 = 300u32 as _;
fn main() {
    let x: i64 = PF_SUSPEND_TASK as _;
    println!("{} {} {}", PF_SUSPEND_TASK, S, x);
}
